module

public import LinearCycles.WordEnvelope
public import LinearCycles.RetainedParts

/-! Exact finite word probabilities extracted from retained expectations. These versions include the case of a letter with zero probability. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {x y : List A} {F : List A → ℝ} {ε : ℝ}

def wordProb (x : List A) := D.keptAvg x.length (fun z => if z = x then 1 else 0)

omit [Fintype V] in
theorem word_nn (x : List A) : 0 ≤ D.wordProb x := by
  apply D.kept_nn
  intro z
  split <;> norm_num

omit [Fintype V] in
theorem kept_at (h : x.length = n) (c : ℝ) :
    D.keptAvg n (fun z => if z = x then c else 0) = D.wordProb x * c := by
  rw [wordProb,h,← D.kept_right]
  apply D.kept_congr
  intro z _
  split <;> simp

omit [Fintype V] in
theorem kept_at_fn (h : x.length = n) (F : List A → ℝ) :
    D.keptAvg n (fun z => if z = x then F z else 0) = D.wordProb x * F x := by
  rw [← D.kept_at h]
  apply D.kept_congr
  intro z _
  split
  · subst z; rfl
  rfl

omit [Fintype V] in
theorem word_sum (s : Finset (List A)) (h : ∀ x ∈ s, x.length = n) (hf : ∀ x, 0 ≤ F x) :
    ∑ x ∈ s, D.wordProb x * F x ≤ D.keptAvg n F := by
  rw [← sum_congr (s₂ := s) (f := fun x => D.keptAvg n (fun z => if z = x then F z else 0))
    rfl (fun x hx => D.kept_at_fn (h x hx) F),← D.kept_sum _ _ (fun x z => if z = x then F z else 0)]
  apply D.kept_mono
  intro x _
  by_cases hx : x ∈ s
  · simp [hx]
  simpa [hx] using hf x

omit [Fintype V] in
theorem word_turn {s : Equiv.Perm A} {v : Equiv.Perm V} (hs : D.Preserves v s) (x : List A) :
    D.wordProb (turn s x) = D.wordProb x := by
  rw [wordProb,turn_length,← D.kept_turn hs]
  apply D.kept_congr
  intro z _
  have he : turn s z = turn s x ↔ z = x := by
    cases z <;> cases x <;> simp [turn]
  simp only [he]

omit [Fintype V] in
theorem word_append (hb : D.Before ε n) (he : ε ≤ 1/2) (h : x.length+y.length < n) :
    D.wordProb (x++y) ≤ 2*(D.wordProb x * D.wordProb y) := by
  unfold wordProb
  rw [List.length_append]
  refine (D.kept_split hb he h (F := fun z => if z = x++y then 1 else 0)
    (by intro z; split <;> norm_num)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change _ ≤ D.wordProb x * D.wordProb y
  rw [← D.kept_at (rfl : x.length = x.length)]
  apply D.kept_mono
  intro z hz
  by_cases hx : z = x
  · subst z
    simp [wordProb]
  have hh (w : List A) : z++w ≠ x++y := by
    intro hh
    apply hx
    have heq := congrArg (List.take x.length) hh
    simpa [List.take_append_of_le_length (show x.length ≤ z.length by omega),
      List.take_of_length_le (show z.length ≤ x.length by omega)] using heq
  simp only [ite_eq_right hx,ite_eq_right (hh _),D.kept_zero,le_refl]

end LinearCycles.Intervals.Model
end
