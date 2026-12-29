module

public import LinearCycles.SiteCeiling

/-! Identify the mass of a rooted pair with the sum over the current waiting families. The diagonal tests also bound all pairs inside the base radius. -/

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

def pairRows (D : Lists I V Ω) (a : V × V) := univ.filter (rooted D a)

omit [DecidableEq I] in
theorem pair_sum (D : Lists I V Ω) (s : State I V Ω) (v z : V) :
    ∑ q ∈ pairRows D (v,z), s.item q = D.pairStrong s v z := by
  have he : D.pairStrong s v z = ∑ i, if D.strong i v then D.pairSite s i v z else 0 := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    simp [Lists.pair_gone D hi]
  rw [pairRows,sum_filter,Fintype.sum_sigma,he]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : D.strong i v
  · rw [ite_eq_left h,Lists.pairSite,sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hv : v ∈ D.sites i q ∧ z ∈ D.sites i q <;>
      simp only [rooted,Lists.foot,State.item,h,true_and,hv,↓reduceIte]
  simp [rooted,h]

omit [DecidableEq I] in
theorem pair_in (ha : S.valid a) : S.rows D a = pairRows D a := by
  ext q
  simp [rows,pairRows,member,ha]

omit [DecidableEq I] in
theorem pair_mass (D : Lists I V Ω) (s : State I V Ω) (ha : S.valid (v,z)) :
    S.mass D (v,z) s.item = D.pairStrong s v z := by rw [mass,pair_in ha,pair_sum]

omit [DecidableEq I] in
theorem root_subset (D : Lists I V Ω) (v z : V) :
    pairRows D (v,z) ⊆ pairRows D (v,v) := by
  intro q hh
  obtain ⟨hu,hs,hv,_⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨hu,hs,hv,hv⟩

omit [DecidableEq I] in
theorem root_bound (D : Lists I V Ω) (s : State I V Ω) (v z : V) :
    D.pairStrong s v z ≤ D.pairStrong s v v := by
  rw [← pair_sum,← pair_sum]
  exact sum_le_sum_of_subset_of_nonneg (root_subset D v z) fun q _ _ => s.nonneg _ _

def FarBound (S : Scheme V) (D : Lists I V Ω) (s : State I V Ω) :=
  ∀ v z, S.horizon < S.metric.dist v z → D.pairStrong s v z ≤ exp (-(100*S.horizon))

omit [DecidableEq I] in
theorem pair_control (hc : S.Affordable D B s.item N) (hB : B.Admissible)
    (hf : S.FarBound D s) (v z : V) :
    D.pairStrong s v z ≤ B.unit*S.multiplier*exp (-S.metric.dist v z) + exp (-(40*S.horizon)) := by
  have hn (q : Item Ω) : 0 ≤ s.item q := s.nonneg _ _
  by_cases hd : S.metric.dist v z ≤ S.base
  · refine (root_bound D s v z).trans ?_
    rw [← pair_mass D s (S.site v)]
    exact (mass_bound hc hB hn (v,v)).trans ((base_ceiling hB v hd).trans
      (le_add_of_nonneg_right (exp_pos _).le))
  by_cases hu : S.metric.dist v z ≤ S.horizon
  · have hv : S.valid (v,z) := .inr ⟨lt_of_not_ge hd,hu⟩
    rw [← pair_mass D s hv]
    exact (mass_bound hc hB hn (v,z)).trans ((pair_decay hB (a := (v,z)) (S := S)
      (lt_of_not_ge hd)).trans (le_add_of_nonneg_right (exp_pos _).le))
  have he := hB.1
  refine (hf v z (lt_of_not_ge hu)).trans (le_add_of_nonneg_of_le
    (by unfold multiplier; positivity) (exp_le_exp.mpr ?_))
  have : 0 ≤ S.horizon := by unfold horizon; positivity
  linarith only [this]

end Scheme

end LinearCycles.ListChoice
end
