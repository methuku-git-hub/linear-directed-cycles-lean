module

public import LinearCycles.Tally

/-! The per-arc and per-vertex sums follow from marginal tests
and from the comparison on each pair of outside endpoints. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {p : ℝ} {J : Arc V → V → ℝ} {F : Triple V} {A B' : Kernel V}
variable {f : Turn V → ℝ} {M : ℝ}

theorem bound_inc (h : Marginals Z W J A B') (e : Arc V)
    (hf : ∀ q, 0 ≤ f q) (h₀ : ∀ q, ¬Legal Z W q → f q = 0)
    (hF : ∀ u j v, 0 ≤ F u j v) (hc : ∀ q, f q ≤ tally p J F q)
    (hn : ∀ u, J e u ≠ 0 → ∑ v, B' e.2 v * F u e.2 v ≤ M)
    (hp : ∀ v, J e v ≠ 0 → ∑ u, A u e.1 * F u e.1 v ≤ M) :
    inc e f ≤ 8*p^2 * W e.1 e.2 * M := by
  have h' := inc_cost e hf (tally_pos h _ hF) hc h₀
  rw [tally_next h,tally_prev h] at h'
  have aux (G : V → ℝ) (hg : ∀ u, J e u ≠ 0 → G u ≤ M) :
      4*p^2 * ∑ u, J e u * G u ≤ 4*p^2 * (W e.1 e.2 * M) := by
    rw [← h.norm e,Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun u _ => ?_
    by_cases hu : J e u = 0
    · simp [hu]
    exact mul_le_mul_of_nonneg_left (hg u hu) (h.nonneg e u)
  exact h'.trans ((add_le_add (aux _ hn) (aux _ hp)).trans (le_of_eq (by ring)))

theorem bound_all (h : Marginals Z W J A B')
    (h₀ : ∀ q, ¬Legal Z W q → f q = 0)
    (hF : ∀ u j v, 0 ≤ F u j v) (hc : ∀ q, f q ≤ tally p J F q)
    (hm : ∑ u, ∑ v, ∑ j ∈ Z, A u j * B' j v * F u j v ≤ M) :
    ∑ q, f q ≤ 4*p^2 * M := by
  refine (all_cost (tally_pos h _ hF) hc h₀).trans ?_
  simp_rw [tally_center h]
  rw [← Finset.mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) hm

theorem tally_sum (p : ℝ) (J : Arc V → V → ℝ) (H : V → Triple V) (q : Turn V) :
    ∑ z, tally p J (H z) q = tally p J (fun u j v => ∑ z, H z u j v) q := by
  simp only [tally,← Finset.mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [Finset.mul_sum]

end LinearCycles.Tests
end
