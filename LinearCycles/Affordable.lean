module

public import LinearCycles.SiteScores

/-! On a surviving list the sum of its comparison factors is bounded, and every test containing it has score below one. -/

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
theorem tangent_nn (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q) (S : Scheme V) (D : Lists I V Ω)
    (a : V × V) (q : Item Ω) : 0 ≤ S.tangent D B W a q :=
  div_nonneg (compare_nn hW S D B a q)
    (mul_nonneg (normal_pos hB S a).le (add_nonneg zero_le_one (load_nn hB hW S D a)))

omit [DecidableEq I] in
theorem share_range (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q) (S : Scheme V) (D : Lists I V Ω)
    (a : V × V) : 0 ≤ S.share D B W a ∧ S.share D B W a ≤ 1 := by
  have hn := load_nn hB hW S D a
  unfold share
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)⟩

omit [DecidableEq I] in
theorem price_nn (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (N : ℕ)
    (q : Item Ω) : 0 ≤ S.price D B W N q :=
  add_nonneg (div_nonneg (sum_nonneg fun a _ => (S.factor_pos _ _ _ _).le) (by positivity))
    (le_min zero_le_one (sum_nonneg fun _ _ => sq_nonneg _))

namespace Affordable
variable (hc : S.Affordable D B W N) (hq : 0 < W q)
include hc hq

omit [DecidableEq I] in
theorem score_lt (ha : S.member D a q) : S.score D B W a < 1 := by
  have hn : 0 ≤ (∑ b ∈ S.tests D q, S.factor D B b q) / (N:ℝ)^30 :=
    div_nonneg (sum_nonneg fun _ _ => (S.factor_pos _ _ _ _).le) (by positivity)
  have he : S.excess D B W q < 1 := by
    by_contra! hh
    have ht := hc q hq
    rw [price,min_eq_left hh] at ht
    linarith only [ht,hn]
  have hh : (max (S.score D B W a) 0)^2 < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun b => (max (S.score D B W b) 0)^2)
      (fun _ _ => sq_nonneg _) (mem_tests.mpr ha)) he
  exact lt_of_le_of_lt (le_max_left _ _) (by nlinarith only [hh])

omit [DecidableEq I] in
theorem factor_sum (hn : 0 < (N:ℝ)) :
    ∑ a ∈ S.tests D q, S.factor D B a q ≤ (N:ℝ)^30 := by
  have he : 0 ≤ min 1 (S.excess D B W q) :=
    le_min zero_le_one (sum_nonneg fun _ _ => sq_nonneg _)
  exact (div_le_one (by positivity)).mp ((le_add_of_nonneg_right he).trans (hc q hq).le)

end Affordable

omit [DecidableEq I] in
theorem compare_cap (hc : S.Affordable D B W N) (hW : ∀ q, 0 ≤ W q) (hn : 0 < (N:ℝ))
    (ha : S.member D a q) : S.compare D B W a q ≤ W q * (N:ℝ)^30 := by
  unfold compare
  rcases (hW q).eq_or_lt with he | hp
  · simp only [← he,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  exact (single_le_sum (f := fun b => S.factor D B b q) (fun b _ => (S.factor_pos D B b q).le)
    (mem_tests.mpr ha)).trans (hc.factor_sum hp hn)

end Scheme

end LinearCycles.ListChoice
end
