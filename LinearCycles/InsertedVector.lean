module

public import LinearCycles.VectorMoments

/-! Attach a unit mass to each newly tested site, and the previously computed vector to each newly inserted correction. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Retained
open Lists
variable {D : Lists I V Ω} {x : Proposals Ω} {P : Law (Proposals Ω)}
    {q : Item Ω} {v : V} {R U : Retained V} {r : Key V → ℝ}
    {b b' : Key V → V → ℝ} {F : Proposals Ω → Key V → ℝ}

def vector (R : Retained V) (b : Key V → V → ℝ) (v : V) :=
  (∑ z ∈ R.sites, point z v) + ∑ j ∈ R.keys, b j v

def extra (R U : Retained V) : Retained V :=
  ⟨R.sites \ U.sites,R.keys \ U.keys⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem vector_nn (hb : ∀ j ∈ R.keys, ∀ v, 0 ≤ b j v) (v : V) :
    0 ≤ R.vector b v :=
  add_nonneg (sum_nonneg fun _ _ => point_nn _ _) (sum_nonneg fun j hj => hb j hj v)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem vector_eq (hb : ∀ j ∈ R.keys, b j = b' j) : R.vector b = R.vector b' := by
  funext v
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => congrFun (hb j hj) v)

variable [Fintype V]

theorem tally_vector (R : Retained V) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (b : Key V → V → ℝ) (x : Proposals Ω) :
    D.tally P (R.vector b) x = (∑ z ∈ R.sites, D.tally P (point z) x) +
      ∑ j ∈ R.keys, D.tally P (b j) x := by
  unfold vector
  rw [tally_add,tally_sum,tally_sum]

theorem dominates (hb : ∀ j ∈ R.keys, ∀ v, 0 ≤ b j v)
    (he : ∀ j ∈ R.keys, ∀ x, |F x j| ≤ D.tally P (b j) x)
    (q : Item Ω) : R.Dominated D q F (D.tally P (R.vector b)) := by
  intro x
  rw [tally_vector]
  have hh (z) (_ : z ∈ R.sites) := tally_nn (point_nn z) D P x
  constructor
  · exact (sum_le_sum (fun j hj => he j hj x)).trans (le_add_of_nonneg_left (sum_nonneg hh))
  rintro ⟨z,hz,hs⟩
  refine ((struck_visit hs).trans (D.tally_point P z x)).trans ?_
  exact (single_le_sum hh hz).trans (le_add_of_nonneg_right
    (sum_nonneg fun j hj => tally_nn (hb j hj) D P x))

theorem added_bound (hs : Scheme.Includes R U)
    (he : ∀ j ∈ (R.extra U).keys, |r j| ≤ D.tally P (b j) x) (q : Item Ω) :
    |R.numerator D q r x - U.numerator D q r x| ≤ 2 * D.tally P ((R.extra U).vector b) x := by
  refine (Capped.raw_insert hs.2 (hit_mono hs.1) (D.contacts_nn _ x)
    (fun hh hu => removed_contact hh hu) r).trans ?_
  rw [tally_vector]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (sum_le_sum fun z _ => D.tally_point P z x) (sum_le_sum he)) (by norm_num)

end Retained

end LinearCycles.ListChoice
end
