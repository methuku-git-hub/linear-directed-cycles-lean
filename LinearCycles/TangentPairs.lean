module

public import LinearCycles.RootedMass

/-! The tangent weight of lists reaching a more distant site decays exponentially up to the comparison horizon. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}

omit [DecidableEq I] in
theorem tangent_bound (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    {Q : Finset (Item Ω)} {u : ℝ} (hu : 0 ≤ u)
    (hc : ∑ q ∈ Q, S.compare D B W a q ≤ u * S.normal B a) :
    ∑ q ∈ Q, S.tangent D B W a q ≤ u := by
  have hl := load_nn hB hW S D a
  have hn := normal_pos hB S a
  unfold tangent
  rw [← Finset.sum_div,div_le_iff₀ (by positivity),← mul_assoc]
  exact hc.trans (le_mul_of_one_le_right (mul_nonneg hu hn.le) (le_add_of_nonneg_right hl))

omit [DecidableEq I] in
theorem tangent_near (hc : S.Affordable D B W N) (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    (ha : S.valid a) (hd : (S.radius a:ℝ) < S.metric.dist a.1 z)
    (hu : S.metric.dist a.1 z ≤ S.horizon) :
    ∑ q ∈ S.visiting D a z, S.tangent D B W a q ≤ exp (-(5*S.metric.dist a.1 z/2)) := by
  have hg : (S.base:ℝ) < S.gap (a.1,z) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (radius_bounds ha).1) hd
  have hb : S.valid (a.1,z) := .inr ⟨hg,hu⟩
  refine tangent_bound hB hW (exp_pos _).le
    ((cross_bound hc hB hW hb hd).trans ((pair_ceiling hB hg).trans ?_))
  rw [normal,scale,mul_left_comm _ B.unit,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.1.le
  change -(3*S.metric.dist a.1 z) ≤ _
  linarith only [hd,(radius_bounds ha).2]

omit [DecidableEq I] in
theorem visited_mass (D : Lists I V Ω) (s : State I V Ω) (S : Scheme V) (a : V × V) (z : V) :
    ∑ q ∈ S.visiting D a z, s.item q ≤ D.pairStrong s a.1 z := by
  rw [← pair_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => s.nonneg _ _
  intro q hq
  obtain ⟨hr,hz⟩ := mem_filter.mp hq
  obtain ⟨_,hs,hv,_⟩ := mem_rows.mp hr
  exact mem_filter.mpr ⟨mem_univ _,hs,hv,hz⟩

omit [DecidableEq I] in
theorem far_comparison (hc : S.Affordable D B s.item N) (hn : 0 < (N:ℝ))
    (hf : S.FarBound D s) (hd : S.horizon < S.metric.dist a.1 z) :
    ∑ q ∈ S.visiting D a z, S.compare D B s.item a q ≤ exp (-(100*S.horizon))*(N:ℝ)^30 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((visited_mass D s S a z).trans (hf _ _ hd))
    (by positivity))
  rw [Finset.sum_mul]
  exact sum_le_sum fun q hq => compare_cap hc (fun _ => s.nonneg _ _) hn
    (mem_rows.mp (mem_filter.mp hq).1)

end Scheme

end LinearCycles.ListChoice
end
