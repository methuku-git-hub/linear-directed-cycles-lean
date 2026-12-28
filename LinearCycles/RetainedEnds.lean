module

public import LinearCycles.RetainedParts

/-! Endpoint marginals of a retained interval are bounded by twice the retained law of the shorter length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {ε : ℝ} {l : ℕ} {F : List A → ℝ}

omit [Fintype V] in
theorem kept_drop (hb : D.Before ε n) (he : ε ≤ 1/2)
    (hk : k < n) (hl : l ≤ k) (hf : ∀ x, 0 ≤ F x) :
    D.keptAvg k (fun x => F (x.drop l)) ≤ 2 * D.keptAvg (k-l) F := by
  have hp := (hb l (by omega)).1
  have h := D.kept_parts hb he hk hl (F := fun _ y => F y) (fun _ => hf)
  rwa [D.kept_const hp] at h

omit [Fintype V] in
theorem kept_take (hb : D.Before ε n) (he : ε ≤ 1/2)
    (hk : k < n) (hl : l ≤ k) (hf : ∀ x, 0 ≤ F x) :
    D.keptAvg k (fun x => F (x.take l)) ≤ 2 * D.keptAvg l F := by
  have hp := (hb (k-l) (by omega)).1
  have h := D.kept_parts hb he hk hl (F := fun x _ => F x) (fun x _ => hf x)
  simp_rw [D.kept_const hp] at h
  exact h

omit [Fintype V] in
theorem kept_bound (hb : D.Before ε n) (hk : k < n) (hf : ∀ x, F x ≤ 1) :
    D.keptAvg k F ≤ 1 := D.kept_le (hb k hk).1 fun x _ => hf x

end LinearCycles.Intervals.Model
end
