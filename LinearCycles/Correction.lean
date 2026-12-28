module

public import LinearCycles.Feedback

/-! Centered feedback under the one-contact rule. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Feedback
open Finset

variable {r : ℝ}

def adjust (r z u : ℝ) := energy r z - energy r (z+u)

theorem adjust_bound (hr : 0 < r) (z u : ℝ) : |adjust r z u| ≤ 2 * |u| := by
  have hl (x y : ℝ) : energy r x - energy r y ≤ 2 * |x-y| := by
    have he : slope r x * (x-y) ≤ 2 * |x-y| := by
      have h := clip_mem (r*x)
      exact (mul_le_mul_of_nonneg_left (le_abs_self (x-y))
        (show 0 ≤ slope r x by unfold slope; linarith)).trans
          (mul_le_mul_of_nonneg_right (by unfold slope; linarith) (abs_nonneg _))
    linarith [(sandwich hr x y).1]
  have h := hl z (z+u)
  have k := hl (z+u) z
  rw [show z - (z+u) = -u by ring,abs_neg] at h
  rw [add_sub_cancel_left] at k
  exact abs_le.mpr ⟨by unfold adjust; linarith,h⟩

theorem expected_adjust {Ω : Type} [Fintype Ω] (hr : 0 < r) (z : ℝ)
    (p : Law Ω) (u : Ω → ℝ) :
    (-slope r z) * p.mean u - r * p.mean (fun a => (u a)^2) ≤
      p.mean (fun a => adjust r z (u a)) := by
  rw [← Law.scale,← Law.scale,← Law.minus]
  apply Law.mono
  intro a
  have h := (sandwich hr z (z+u a)).2
  rw [add_sub_cancel_left] at h
  unfold adjust
  linarith

variable {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (U : ∀ i, Ω i → ℝ)

def average := ∑ i, (P i).mean (U i)
def raw (x : ∀ i, Ω i) := ∑ i, U i (x i)
def error := ∑ i, (P i).mean (fun a => (U i a)^2)

/-- A surviving path has at most one nonzero increment in the test.
The expected terms still use the original, unconditioned proposal laws. -/
theorem feedback (hr : 0 < r) (Z : ℝ) (x : ∀ i, Ω i)
    (h : ∀ i j, U i (x i) ≠ 0 → U j (x j) ≠ 0 → i = j) :
    let z := Z - average P U
    (∑ i, (adjust r z (U i (x i)) -
      (P i).mean (fun a => adjust r z (U i a)))) ≤
      energy r Z - energy r (z + raw U x) + r * error P U := by
  classical
  let z := Z - average P U
  have he : ∑ i, adjust r z (U i (x i)) = adjust r z (raw U x) := by
    by_cases ha : ∃ i, U i (x i) ≠ 0
    · obtain ⟨j,hj⟩ := ha
      have hz (i : ι) (_ : i ∈ univ) (hi : i ≠ j) : U i (x i) = 0 := by
        by_contra hn
        exact hi (h i j hn hj)
      unfold raw
      rw [sum_eq_single_of_mem j (mem_univ j) (by
        intro i hi hn; simp [adjust,hz i hi hn]),sum_eq_single_of_mem j (mem_univ j) hz]
    push Not at ha
    simp [raw,ha,adjust]
  have hm := sum_le_sum (s := univ) fun i _ => expected_adjust hr z (P i) (U i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hm
  have hk : energy r z + slope r z * average P U ≤ energy r Z := by
    have h' := (sandwich hr z Z).1
    rwa [show Z - z = average P U by unfold z; ring] at h'
  dsimp only
  rw [sum_sub_distrib,he]
  unfold adjust at *
  unfold error average at *
  change energy r z - energy r (z + raw U x) - _ ≤ energy r Z - energy r (z + raw U x) + _
  simp only [z,average] at *
  linarith

end LinearCycles.Feedback
end
