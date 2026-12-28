module

public import LinearCycles.Law

/-! Finite relative entropy. Absolute continuity is explicit since
Lean uses real logarithms with log 0 defined. The square-root argument
gives an adequate absolute constant in the variation estimate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}

def AC (p q : A → ℝ) := ∀ x, p x ≠ 0 → q x ≠ 0

def cost (p q : A → ℝ) := ∑ x, p x * log (p x / q x)

theorem sqrt_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≠ 0 → b ≠ 0) :
    (√a - √b)^2 ≤ b-a + a * log (a/b) := by
  rcases ha.eq_or_lt with he|hp
  · rw [← he]; simp [sq_sqrt hb]
  have hq := lt_of_le_of_ne hb (hc hp.ne').symm
  have he := log_le_sub_one_of_pos (by positivity : 0 < √b / √a)
  rw [log_div (by positivity) (by positivity),log_sqrt hb,log_sqrt ha] at he
  have hf := mul_le_mul_of_nonneg_left he (sq_nonneg (√a))
  rw [mul_comm _ (_ / _ - 1),sub_mul,div_mul_eq_mul_div] at hf
  have hm : √b * (√a)^2 / √a = √a*√b := by field_simp
  rw [hm,sq_sqrt ha,one_mul] at hf
  rw [log_div hp.ne' hq.ne',sub_sq,sq_sqrt ha,sq_sqrt hb]
  linarith

theorem variation_atom {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≠ 0 → b ≠ 0)
    (η : ℝ) :
    η * |a-b| ≤ b-a + a * log (a/b) + η^2 * ((a+b)/2) := by
  have he := sqrt_lower ha hb hc
  have hs : (√a+√b)^2 ≤ 2*(a+b) := by
    nlinarith [sq_sqrt ha,sq_sqrt hb,sq_nonneg (√a-√b)]
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg η)
  have hid : (√a-√b)*(√a+√b) = a-b := by
    rw [mul_comm,← sq_sub_sq,sq_sqrt ha,sq_sqrt hb]
  have h₁ := sq_nonneg ((√a-√b) - η/2*(√a+√b))
  have h₂ := sq_nonneg ((√a-√b) + η/2*(√a+√b))
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),← hid]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h),← hid]
  linarith

theorem variation_bound (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hn : ∑ x, p x = 1) (hm : ∑ x, q x = 1) (hc : AC p q) (η : ℝ) :
    η * ∑ x, |p x - q x| ≤ cost p q + η^2 := by
  have he := sum_le_sum (s := univ) fun x _ => variation_atom (hp x) (hq x) (hc x) η
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← sum_div,sum_add_distrib,hn,hm] at he
  unfold cost
  linarith

theorem divergence_nonneg (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hn : ∑ x, p x = 1) (hm : ∑ x, q x = 1) (hc : AC p q) : 0 ≤ cost p q := by
  simpa using variation_bound hp hq hn hm hc 0

end LinearCycles.Info
end
