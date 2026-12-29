module

public import LinearCycles.StrongCurrent
public import LinearCycles.TurnFamilies
public import LinearCycles.ViableJump

/-! Before the first nonempty reservation experiment, every marked price is still at its opening value. Afterwards we require a test of a family only while an event using that family is possible. -/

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
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {S : Finset ι} {A : Finset (Place p × V)} {v : V}
variable {Z : Type} {T₀ : Z → Type} [∀ k, Fintype (T₀ k)]
    {F' : ∀ k, Sites.Family (T₀ k) (Place p) V} {Y' : ∀ k, T₀ k → Finset (Place p)}
    {d J₀ : ℕ}
namespace Stage

def liveMinor (E : Experiment P V ρ δ N) (J : ℕ → ι) (n F₀ d : ℕ) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F' k) (Y' k) o) (spacing N) c₀) (x : ∀ i, Ω i) :=
  ∀ j < n, ∀ A k, possible P (past J j) x (H.value k) →
    current E J j F₀ (W k) x A ≤ strongCost N d

theorem idle (hh : ∀ i ∈ past J j, ∀ a, E.reserve i a = ∅) :
    current E J j F₀ W x A = scaled F₀ W A := by
  refine congrArg (_ * ·) (sum_congr rfl fun o _ => ?_)
  unfold Prices.adjusted weight
  have hu (i : ι) (hi : i ∈ past J j) :
      factor P (E.hit ((guardSlots F Y₀ o).sites (spacing N) A)) i (x i) = 1 := by
    simp [factor,q,Law.prob,Experiment.hit,hh i hi]
  rw [prod_eq_one hu,mul_one]

theorem zero_current (hh : ∀ o, (W o).value A = 0) :
    current E J j F₀ W x A = 0 := by simp [current,Prices.adjusted,weight,hh]

theorem idle_strong {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (s : Stage E p J n F₀ D₂) (h : StrongStart F₀ d W) (he : Exponents J₀ d D₂ F₀)
    (hh : ∀ i ∈ past J j, ∀ a, E.reserve i a = ∅) :
    current E J j F₀ W x A ≤ strongCost N d := by
  rw [idle hh]
  exact (s.small_start he h A).trans ((le_add_of_nonneg_right
    (by unfold cutoff; positivity)).trans (he.price s.one))

end Stage

end LinearCycles.Guards
end
