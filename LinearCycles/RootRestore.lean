module

public import LinearCycles.RootCharge
public import LinearCycles.CoreStrong

/-! Restore the witness window in the actual weights. The cumulative price, including both disclosures and both end deletions, is at most two. -/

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
variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type} [∀ i, Fintype (Ω' i)]
  {P' : ∀ i, Law (Ω' i)} {ρ' δ' : ℝ} {E' : Experiment P' V ρ' δ' N}
  {J' : ℕ → ι'} {n' : ℕ} {x' : ∀ i, Ω' i} {u' : T → ℝ}
variable [Fintype V]
namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
variable {v : V}

def witnessResult (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (F : Sites.Family T (Place p) V) (v : V) (hw : ∀ o, 0 ≤ w o)
    (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) :=
  s'.after (s.after (rootedPrices F (rooted F v N) N D₂ hw) x) x'

theorem witness_restore (F : Sites.Family T (Place p) V) (v : V) (hw : ∀ o, 0 ≤ w o)
    (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) (o : T) :
    s.finalMass s' F x x' o * w o ≤ 2*(s.witnessResult s' F v hw x x' o).value ∅ := by
  have hh : (actualStart F N D₂ o).value ∅ * w o =
      1 * (rootedPrices F (rooted F v N) N D₂ hw o).value ∅ := by
    rw [actual_empty,one_mul,rootedPrices,begin_empty]
  have h₁ := s.witness_pass (hw o) hh.le x
  have h₂ := s'.witness_pass (hw o) h₁ x'
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (s'.scale.charge s'.site (by rw [one_mul]; exact s.scale.fee s.site))
    ((s.witnessResult s' F v hw x x' o).nonneg ∅))

end Stage

end LinearCycles.Guards
end
