module

public import LinearCycles.ProperFactors

/-! Isolate a specified interval while keeping arbitrary nonnegative tests on
all three pieces. The bounds apply before and after normalization. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} [Fintype A] (P : Law A) {a b k n : ℕ} {f : List A → ℝ}
variable {F G H : List A → ℝ} {ε : ℝ}

def insertTest (f F : List A → ℝ) (x : List A) := weight f x * F x

omit [Fintype A] in
theorem weight_three {x : List A} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ha : a ≤ b) (hb : b ≤ x.length) :
    weight f x ≤ weight f (part x 0 a) * weight f (part x a b) * weight f (part x b x.length) := by
  rw [weight_part _ _ (Nat.zero_le _) (ha.trans hb),weight_part _ _ ha hb,
    weight_part _ _ hb le_rfl]
  have hu (i) : 0 ≤ factors f x i ∧ factors f x i ≤ 1 := hf _
  exact (mass_upper hu (Nat.zero_le b) hb).trans
    (mul_le_mul_of_nonneg_right (mass_upper hu (Nat.zero_le a) ha)
      (prod_nonneg fun _ _ => (hu _).1))

theorem isolate_block (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ha : a ≤ b) (hb : b ≤ n)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (hH : ∀ x, 0 ≤ H x) :
    avg P n (fun x => weight f x * (F (part x 0 a) * G (part x a b) * H (part x b n))) ≤
      avg P a (insertTest f F) * avg P (b-a) (insertTest f G) *
      avg P (n-b) (insertTest f H) := by
  rw [← avg_triple P _ _ _ ha hb]
  refine avg_mono _ fun x hx => ?_
  have h := weight_three hf ha (hb.trans_eq hx.symm)
  rw [hx] at h
  refine (mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_nonneg (hF _) (hG _)) (hH _))).trans_eq ?_
  unfold insertTest
  ring

theorem triple_total (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (he : ε ≤ 1/2) (hj : ∀ i ≤ n, Joined P f ε i) (ha : a ≤ b) (hb : b ≤ n) :
    total P f a * total P f (b-a) * total P f (n-b) ≤ 4*total P f n := by
  have h₁ := isolate P hf he (hj b hb) ha
  have h₂ := isolate P hf he (hj n le_rfl) hb
  linarith [mul_le_mul_of_nonneg_right h₁ (total_nonneg P hf (n-b))]

theorem middle_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (he : ε ≤ 1/2) (hj : ∀ i ≤ n, Joined P f ε i) (ha : a ≤ b) (hb : b ≤ n)
    {p : ℝ} (hp : 0 ≤ p) (hG : ∀ x, 0 ≤ G x)
    (hg : avg P (b-a) (insertTest f G) ≤ total P f (b-a)*p) :
    avg P n (fun x => weight f x * G (part x a b)) ≤ total P f n * (4*p) := by
  have hu := isolate_block P hf ha hb (fun _ => zero_le_one) hG (fun _ => zero_le_one)
  simp only [show insertTest f (fun _ => 1) = weight f from funext (fun _ => mul_one _),
    one_mul,mul_one] at hu
  refine hu.trans ?_
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (total_nonneg P hf a)) (total_nonneg P hf (n-b))
  unfold total at *
  exact hm.trans (by
    have hh := triple_total P hf he hj ha hb
    unfold total at hh
    linarith [mul_le_mul_of_nonneg_right hh hp])

end LinearCycles.Intervals
end
