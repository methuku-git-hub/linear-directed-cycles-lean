module

public import LinearCycles.GuardStage

/-! Transport each marked version separately across an experiment and apply the same list deletion to all its versions. This supplies the next experiment with its full comparison and initial bounds. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}
variable {w : T → ℝ}

structure Starts (F₀ : ℕ) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1) : Prop where
  count : F.slots.card ≤ N^2
  active : ∀ o, Y₀ o ⊆ F.deep
  value : ∀ A, scaled F₀ W A ≤ 12
  extra : ∀ A : Finset (Place p × V), 1 ≤ A.card → scaled F₀ W A ≤ cutoff N (10*F₀)

theorem Starts.ready {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (h : Starts F₀ W) : Ready F₀ W :=
  ⟨h.count,one_le_exp_iff.mpr (by norm_num),h.active,fun A => (h.value A).trans (by norm_num)⟩

namespace Stage
variable (s : Stage E p J n F₀ D₂)
include s

def deliver (s : Stage E p J n F₀ D₂)
    (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (x : ∀ i, Ω i) (hu : ∀ o, 0 ≤ u o) (o : T) :
    Prices (guardSlots F Y₀ o) (spacing N) (c₀*exp (2*(windowSize p.radius N:ℝ)*ρ)) :=
  (W o).pass E (slots_window s.scale _ (fun _ => rfl)) x (hu o)

theorem upper (h : Ready F₀ W) (hx : s.passed h x) (hj : j ≤ n) (A : Finset (Place p × V)) :
    current E J j F₀ W x A ≤ scaled F₀ W A + cutoff N (3*D₂) := by
  linarith only [(le_abs_self _).trans (s.deviation h hx hj A)]

theorem delivery_le (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (x : ∀ i, Ω i) (hu : ∀ o, 0 ≤ u o) (hu' : ∀ o, u o ≤ 1) (A : Finset (Place p × V)) :
    scaled F₀ (s.deliver W x hu) A ≤ current E J n F₀ W x A := by
  rw [scaled,current,s.full]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun o _ => ?_) (by unfold markFactor; positivity)
  exact mul_le_of_le_one_left ((W o).adjusted_nn _ _ _ _) (hu' o)

theorem loss_identity (h : Ready F₀ W) (hx : s.passed h x) (hu : ∀ o, 0 ≤ u o) :
    scaled F₀ W ∅ - cutoff N (3*D₂) ≤ scaled F₀ (s.deliver W x hu) ∅ +
      ∑ o, (1-u o) * (W o).adjusted E univ x ∅ := by
  have he := (neg_le_abs _).trans (s.deviation h hx le_rfl ∅)
  rw [current,s.full,card_empty,pow_zero,one_mul] at he
  have hh : scaled F₀ (s.deliver W x hu) ∅ + ∑ o, (1-u o) * (W o).adjusted E univ x ∅ =
      ∑ o, (W o).adjusted E univ x ∅ := by
    rw [scaled,card_empty,pow_zero,one_mul,← sum_add_distrib]
    refine sum_congr rfl fun o _ => ?_
    simp only [deliver,Prices.pass]
    ring
  rw [hh]
  linarith only [he]

theorem next_ready {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (h : Starts F₀ W) (hx : s.passed h.ready x) (hu : ∀ o, 0 ≤ u o) (hu' : ∀ o, u o ≤ 1) :
    Ready F₀ (s.deliver W x hu) := by
  refine ⟨h.count,by rw [one_mul]; exact s.scale.fee s.site,h.active,fun A => ?_⟩
  refine (s.delivery_le W x hu hu' A).trans ((s.upper h.ready hx le_rfl A).trans ?_)
  have hh : cutoff N (3*D₂) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.one)
  linarith only [h.value A,hh]

end Stage

end LinearCycles.Guards
end
