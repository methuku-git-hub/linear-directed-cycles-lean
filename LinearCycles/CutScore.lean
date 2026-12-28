module

public import LinearCycles.Scores

/-! If a center sends little weight across a cut, its score is near its
own color. The score is normalized using sampled rows of K squared. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

theorem score_endpoint (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B)
    (hp : 0 < τ) (hs : τ ≤ 1/10^6) (e i : V)
    {S : Finset V} (hS : S ⊆ Z) (hl : ∑ j ∈ S, arcWeight T Z e i j ≤ B/1000) :
    score K Z B i S ≤ 1/20 := by
  have hu : 995/1000 ≤ normAt (two (Q K)) (Z \ S) B i := by
    have he := sum_sdiff hS (f := arcWeight T Z e i)
    rw [(exact_balance ht c h hb hp (by linarith) e i).1] at he
    have hv := (volume_bound ht hk c h hb hp (by linarith) i).1
    have hw := sum_le_sum (s := Z \ S) (fun j _ => weight_upper c h hk hb hp hs e i j)
    rw [← Finset.mul_sum] at hw
    have ha : 1-4*τ-1/1000 ≤ (1+10*τ) * normAt (two (Q K)) (Z \ S) B i := by
      apply le_of_mul_le_mul_left _ hb
      unfold normAt
      linarith
    by_contra! hh
    linarith [mul_lt_mul_of_pos_left hh (show 0 < 1+10*τ by positivity)]
  have hq := Q_stochastic hk
  have hq₂ : ∑ j, two (Q K) i j = 1 := (conv_stochastic hq hq).row i
  have htot := (abs_le.mp (c.rowQ i)).2
  rw [hq₂] at htot
  have hs' : normAt (two (Q K)) S B i ≤ 1+τ^2-995/1000 := by
    unfold normAt at *
    have hsum := congrArg (fun z : ℝ => B*z) (sum_sdiff hS (f := two (Q K) i))
    simp only [mul_add] at hsum
    linarith
  have hq' : normAt (two K) S B i ≤ 4 * normAt (two (Q K)) S B i := by
    unfold normAt
    rw [mul_left_comm (4:ℝ),Finset.mul_sum _ _ 4]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => square_le_Q hk i j) hb.le
  have hτ : τ^2 ≤ 1/10^6 := by nlinarith
  have hsc := (abs_le.mp (score_approx c hk hb (by linarith) i hS)).2
  linarith

theorem score_compl (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hs : τ^2 < 1) (v : V) {S : Finset V} (hS : S ⊆ Z) :
    score K Z B v (Z \ S) + score K Z B v S = 1 :=
  (sum_sdiff hS).trans (score_one c hk hs v)

theorem score_separates (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B)
    (hp : 0 < τ) (hs : τ ≤ 1/10^6) (e : V) {S : Finset V} (hS : S ⊆ Z)
    (i : V)
    (hl : ∑ j ∈ Z, (if (i ∈ S ↔ j ∈ S) then 0 else arcWeight T Z e i j) ≤ B/1000) :
    |(if i ∈ S then 1 else 0) - score K Z B i S| ≤ 1/20 := by
  have hτ : τ^2 < 1 := by nlinarith
  have hr := score_range c hk hb hτ i hS
  by_cases he : i ∈ S
  · have hc : ∑ j ∈ Z \ S, arcWeight T Z e i j ≤ B/1000 := by
      rw [show Z \ S = Z.filter fun j => j ∉ S by ext; simp,sum_filter]
      simpa [he,ite_not] using hl
    have h' := score_endpoint ht c h hk hb hp hs e i sdiff_subset hc
    rw [ite_eq_left he,abs_of_nonneg (sub_nonneg.mpr hr.2)]
    linarith [score_compl c hk hτ i hS]
  have hc : ∑ j ∈ S, arcWeight T Z e i j ≤ B/1000 := by
    rw [show S = Z.filter fun j => j ∈ S by
      ext j; rw [mem_filter]; exact ⟨fun hm => ⟨hS hm,hm⟩,And.right⟩,
      sum_filter]
    simpa [he,ite_not] using hl
  rw [ite_eq_right he,zero_sub,abs_neg,abs_of_nonneg hr.1]
  exact score_endpoint ht c h hk hb hp hs e i hS hc

end LinearCycles.Kernel
end
