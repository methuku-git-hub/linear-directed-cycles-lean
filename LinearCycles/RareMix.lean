module

public import LinearCycles.ListListProduct

/-! A second factorial moment estimate for interpolation. A large total of small independent charges must include a large contribution from unequal coordinates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

omit [DecidableEq I] in
theorem diagonal_deficit {a : I → ℝ} {u : ℝ}
    (hn : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ r/2) (hr : 0 ≤ r)
    (hm : u ≤ 1) (hz : ∑ i, a i ≤ r → u = 0) :
    (∑ i, a i * a i) + (r^2/2)*u ≤ (∑ i, a i) * ∑ i, a i := by
  have hh := sum_nonneg (s := univ) fun i _ => hn i
  have hd := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hu i) (hn i)
  rw [← Finset.sum_mul] at hd
  by_cases he : ∑ i, a i ≤ r
  · rw [hz he,mul_zero,add_zero,Finset.sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (single_le_sum
      (f := a) (fun j _ => hn j) (mem_univ i)) (hn i)
  have hs := le_of_not_ge he
  linarith only [hd,mul_le_mul_of_nonneg_left hm (sq_nonneg r),
    mul_le_mul_of_nonneg_right hs hr,mul_le_mul_of_nonneg_left hs hh]

theorem rare_mean (P : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (g : (∀ i, Ω i) → ℝ)
    (hn : ∀ i a, 0 ≤ f i a) (hu : ∀ i a, f i a ≤ r/2) (hr : 0 ≤ r)
    (hm : ∀ x, g x ≤ 1) (hz : ∀ x, ∑ i, f i (x i) ≤ r → g x = 0) :
    (r^2/2) * (independent P).mean g ≤ (∑ i, (P i).mean (f i))^2 := by
  have he := (independent P).mono fun x => diagonal_deficit
    (fun i => hn i (x i)) (fun i => hu i (x i)) hr (hm x) (hz x)
  rw [Law.plus,Law.scale,sum_mean P (fun i a => f i a * f i a)] at he
  rw [sq (∑ i, (P i).mean (f i))]
  exact le_of_add_le_add_left (he.trans (cross_sum P hn hn))

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v z : V} {N : ℕ}
    {s : State I V Ω} {T : I → V → ℝ} {p : ℝ} {Λ : ∀ i, Law (Option (Ω i))}
    {x : Proposals Ω} {B C : V → ℝ} {θ u : ℝ} {q : Item Ω}
    {P : Law (Proposals Ω)}
variable [Fintype V]

theorem Trial.mix_mean (ha : D.Trial s p) (ht : D.Pins T N) (hs : D.Short N)
    (hc : ChargeScale N) (hl : ha.Sparse) (i : I) :
    (allowance N ^ 2/2) * (independent ha.law).mean (D.mixing T N i) ≤
      (p*endCount N)^2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := hc.large; omega)
  have hh (l a) : 0 ≤ D.weakPay T i l a := ht.bill_nn _ _ _ _
  refine (rare_mean ha.law (D.weakPay T i) (D.mixing T N i) hh
    (fun l a => (ht.per_target hs _ _ _ _).trans hc.margin) (by unfold allowance; positivity)
    (fun x => (D.mix_range T N i x).2) (fun _ => no_mix hp)).trans ?_
  exact pow_le_pow_left₀ (sum_nonneg fun l _ => (ha.law l).ge_zero (hh l)) (ha.weak_mean ht hl i) _

end Lists

end LinearCycles.ListChoice
end
