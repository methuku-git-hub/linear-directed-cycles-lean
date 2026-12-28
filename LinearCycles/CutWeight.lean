module

public import LinearCycles.Mixed

/-! A uniform lower bound on the weight of every nontrivial center cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

theorem mixed_intersection (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hb : 0 < B) (hs : τ^2 < 1) {S J : Finset V} (hS : S ⊆ Z)
    (hJ : J ⊆ Z) {v : V} (he : 995/1000 ≤ score K Z B v J)
    (hm : Mixed K Z B S v) (d : Prop) :
    19/200 ≤ score K Z B v (J ∩ colors S d Z) := by
  have hh : 1/10 ≤ score K Z B v (colors S d Z) := by
    by_cases hd : d
    · have h : colors S d Z = S := by
        ext i
        simp only [colors,mem_filter,hd,iff_true]
        exact ⟨And.right,fun hi => ⟨hS hi,hi⟩⟩
      rw [h]; exact hm.1
    have h : colors S d Z = Z \ S := by ext; simp [colors,hd]
    rw [h]
    linarith [score_compl c hk hs v hS,hm.2]
  have hu : score K Z B v (J ∪ colors S d Z) ≤ 1 :=
    (score_range c hk hb hs v (union_subset hJ (filter_subset _ _))).2
  have ht : score K Z B v (J ∪ colors S d Z) + score K Z B v (J ∩ colors S d Z) =
      score K Z B v J + score K Z B v (colors S d Z) := sum_union_inter
  linarith

theorem mixed_payment (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    (hd : 0 < D) (e : V) {S : Finset V} (hS : S ⊆ Z) {v : V}
    (hm : Mixed K Z B S v) (hr : 99/100 ≤ reverseMass K D R v)
    {a : V} (ha : a ∈ reps K D R v) (d : Prop) :
    repWeight K D R a v * (19/200) ≤
      ∑ j ∈ colors S d Z, follows T Z e a j := by
  let J := eligible K D R Z a v
  have he := mixed_intersection c hk hb (by nlinarith) hS (show J ⊆ Z from filter_subset _ _)
    (eligible_score c hk hb hp hs ha) hm d
  refine (mul_le_mul_of_nonneg_left he (repWeight_pos hk hd hr ha).le).trans ?_
  rw [score,Finset.mul_sum]
  refine le_trans (b := ∑ j ∈ J ∩ colors S d Z, follows T Z e a j) ?_ ?_
  · exact sum_le_sum fun j hj => eligible_bound c h hk hb hp hs hd e hr (mem_inter.mp hj).1
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => following_nonneg h (by linarith) _ _ _)

theorem cut_weight (hc : Connected X) (ht : VertexTransitive X)
    (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4)
    {ξ : ℝ} (hd : 0 < D) (he : ∀ a, badMiddle K D a ≤ ξ)
    (hx : 2*ξ + 16*τ^3 ≤ 1/10^5)
    (e : V) {S : Finset V} (hS : S ⊆ Z) (hi : S.Nonempty) (hj : (Z \ S).Nonempty) :
    min B D / 1000 ≤ cost S Z (arcWeight T Z e) := by
  rcases mixed_or_cost hc ht c h hk hb hp hs hvar e hS hi hj with ⟨v,hm⟩|hu
  · obtain ⟨d,hd'⟩ := minority ht c h hb hp hs e S
    have hr := reps_mass ht h hk hd he hx v
    have h₀ := sum_le_sum (s := reps K D R v) fun a ha =>
      mixed_payment c h hk hb hp hs hd e hS hm hr ha (¬d a)
    rw [← sum_mul,repWeight_sum hr] at h₀
    have hh := h₀.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => sum_nonneg fun j _ => following_nonneg h (by linarith) e a j)).trans hd')
    linarith [min_le_right B D]
  linarith [min_le_left B D]

end LinearCycles.Kernel
end
