module

public import LinearCycles.RejectTail
public import LinearCycles.Simultaneous

/-! Local upper tails for charges whose sum has expectation at most half its budget. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

variable (P : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) {S : Finset I} {u : ℝ}

def within (u : ℝ) (x : ∀ i, Ω i) := ∑ i, f i (x i) ≤ u

theorem within_reads (hs : ∀ i a, (P i).mass a ≠ 0 → f i a ≠ 0 → i ∈ S) :
    ReadsOn P S (within f u) := by
  intro x y hx hy ha
  have he : (∑ i, f i (x i)) = ∑ i, f i (y i) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [ha i hi]
    have hz (z : ∀ i, Ω i) (h : (independent P).mass z ≠ 0) : f i (z i) = 0 :=
      Classical.byContradiction fun hg => hi (hs _ _ (fun hh => h (prod_eq_zero (mem_univ i) hh)) hg)
    rw [hz x hx,hz y hy]
  unfold within
  rw [he]

theorem within_reliable (hs : ∀ i a, (P i).mass a ≠ 0 → f i a ≠ 0 → i ∈ S)
    (hn : ∀ i a, 0 ≤ f i a) (ht : ∀ i a, f i a ≤ b) (hb : 0 < b) (hu : 0 < u)
    (he : ∑ i, (P i).mean (f i) ≤ u/2) :
    Reliable P S (u/(24*b)) (within f u) := by
  refine ⟨within_reads P f hs,?_⟩
  have hv : 2*b*(∑ i, (P i).mean (f i)) ≤ b*u := by
    linarith only [mul_le_mul_of_nonneg_left he hb.le]
  have hh := osc_tail P (sum_osc f hn) ht hb hv (by positivity)
    (by positivity : 0 < u/2)
  rw [sum_mean,show (u/2)^2 / (4 * (b*u + b * (u/2))) = u/(24*b) by field_simp; ring] at hh
  refine le_trans ?_ hh
  apply Law.mono
  intro x
  split
  next hx =>
    have h' : u < ∑ i, f i (x i) := lt_of_not_ge hx
    rw [ite_eq_left (show (∑ i, (P i).mean (f i)) + u/2 ≤ ∑ i, f i (x i) by linarith)]
  split <;> norm_num

end LinearCycles.ListChoice
end
