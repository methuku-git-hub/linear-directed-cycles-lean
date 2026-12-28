module

public import LinearCycles.EndLoss
public import LinearCycles.SecondStage

/-! Restrict to any fixed subset of the lists. Restriction commutes with every disclosure and all later list deletions. -/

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

def Prices.onlyIf {Q : Slots I V} (W : Prices Q D c₀) (b : Prop) : Prices Q D c₀ where
  value A := if b then W.value A else 0
  nonneg A := by split <;> [exact W.nonneg _; exact le_rfl]
  factor := W.factor
  support := by
    intro A ha
    split at ha
    · exact W.support A ha
    exact False.elim (lt_irrefl _ ha)
  compare := by
    intro A a ha
    by_cases h : b
    · simp only [ite_eq_left h]
      exact W.compare A a ha
    simp [h]

def restrict (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀) (f : T → Prop) :=
  fun o => (W o).onlyIf (f o)

theorem scaled_restrict (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (f : T → Prop) (F₀ : ℕ) (A : Finset (Place p × V)) :
    scaled F₀ (restrict W f) A ≤ scaled F₀ W A := by
  unfold scaled
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun o _ => ?_) (by unfold markFactor; positivity)
  simp only [restrict,Prices.onlyIf]
  split <;> [exact le_rfl; exact (W o).nonneg A]

theorem Starts.restrict {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (h : Starts F₀ W) (f : T → Prop) : Starts F₀ (Guards.restrict W f) :=
  ⟨h.count,h.active,fun A => (scaled_restrict W f F₀ A).trans (h.value A),
    fun A ha => (scaled_restrict W f F₀ A).trans (h.extra A ha)⟩

theorem Ready.restrict (h : Ready F₀ W) (f : T → Prop) : Ready F₀ (Guards.restrict W f) :=
  ⟨h.count,h.charge,h.active,fun A => (scaled_restrict W f F₀ A).trans (h.value A)⟩

omit [DecidableEq ι] in
theorem adjusted_restrict (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (f : T → Prop) (E : Experiment P V ρ δ N) (S : Finset ι) (x : ∀ i, Ω i)
    (A : Finset (Place p × V)) (o : T) :
    (restrict W f o).adjusted E S x A = if f o then (W o).adjusted E S x A else 0 := by
  simp only [restrict,Prices.onlyIf,Prices.adjusted,weight,ite_mul,zero_mul]

theorem Stage.deliver_restrict (s : Stage E p J n F₀ D₂)
    (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (x : ∀ i, Ω i) (hu : ∀ o, 0 ≤ u o) (f : T → Prop) :
    s.deliver (restrict W f) x hu = restrict (s.deliver W x hu) f := by
  funext o
  have he : ∀ A, (s.deliver (restrict W f) x hu o).value A =
      (restrict (s.deliver W x hu) f o).value A := by
    intro A
    change u o * (restrict W f o).adjusted E univ x A =
      if f o then u o * (W o).adjusted E univ x A else 0
    rw [adjusted_restrict,mul_ite,mul_zero]
  cases h₁ : s.deliver (restrict W f) x hu o
  cases h₂ : restrict (s.deliver W x hu) f o
  simp only [h₁,h₂] at he
  congr 1
  exact funext he

end LinearCycles.Guards
end
