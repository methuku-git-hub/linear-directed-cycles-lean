module

public import LinearCycles.Disclosure

/-! Renormalized path weights and the conditional exposure identity in Section 5.5.
The initial value may absorb any nonnegative fixed coefficient and scaling factor. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))
  (H : ∀ i, Ω i → Prop)

def q (i : ι) := (P i).prob (H i)

omit [Fintype ι] [DecidableEq ι] in
theorem q_nonneg (i : ι) : 0 ≤ q P H i := ((P i).prob_range _).1

def factor (i : ι) (a : Ω i) : ℝ :=
  if H i a then 0 else (1 - q P H i)⁻¹

def weight (w : ℝ) (S : Finset ι) (x : ∀ i, Ω i) : ℝ := w * ∏ i ∈ S, factor P H i (x i)

def test (w : ℝ) (f : (∀ i, Ω i) → ℝ) (S : Finset ι) (x : ∀ i, Ω i) : ℝ :=
  (reveal P S x).mean fun y => weight P H w univ y * f y

variable (h : ∀ i, q P H i < 1)

def tilted (i : ι) : Law (Ω i) :=
  (P i).conditioned (fun a => ¬ H i a) (by rw [prob_compl]; exact sub_pos.mpr (h i))

omit [Fintype ι] [DecidableEq ι] in
theorem tilt_mass (i : ι) (a : Ω i) :
    (tilted P H h i).mass a = (P i).mass a * factor P H i a := by
  simp only [tilted,conditioned,prob_compl,factor,q,div_eq_mul_inv]
  by_cases e : H i a <;> simp [e]

variable (w : ℝ) (f : (∀ i, Ω i) → ℝ) (S : Finset ι) (x y : ∀ i, Ω i)

omit [Fintype ι] [DecidableEq ι] in
theorem factor_nonneg (i : ι) (a : Ω i) : 0 ≤ factor P H i a := by
  unfold factor
  split
  · exact le_rfl
  exact inv_nonneg.mpr (sub_nonneg.mpr ((P i).prob_range _).2)

omit [Fintype ι] [DecidableEq ι] in
theorem weight_nonneg (hw : 0 ≤ w) : 0 ≤ weight P H w S x :=
  mul_nonneg hw (prod_nonneg fun i _ => factor_nonneg P H i _)

theorem test_nonneg (hw : 0 ≤ w) (hf : ∀ z, 0 ≤ f z) : 0 ≤ test P H w f S x :=
  ge_zero _ fun z => mul_nonneg (weight_nonneg P H w _ z hw) (hf z)

omit [Fintype ι] in
theorem weight_insert (j : ι) (hj : j ∉ S) (a : Ω j) :
    weight P H w (insert j S) (Function.update x j a) =
      weight P H w S x * factor P H j a := by
  unfold weight
  rw [prod_insert hj,Function.update_self]
  have e : (∏ i ∈ S, factor P H i (Function.update x j a i)) = ∏ i ∈ S, factor P H i (x i) := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi))]
  rw [e]; ring

theorem tilt_atom :
    (reveal P S x).mass y * weight P H w univ y =
      weight P H w S x * (reveal (tilted P H h) S x).mass y := by
  have e (i : ι) :
      (freeze P S x i).mass (y i) * factor P H i (y i) =
        (if i ∈ S then factor P H i (x i) else 1) *
          (freeze (tilted P H h) S x i).mass (y i) := by
    by_cases hi : i ∈ S
    · by_cases he : x i = y i <;> simp [freeze,hi,point,he]
    simp [freeze,hi,tilt_mass]
  have ht := prod_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_ite_mem,univ_inter] at ht
  simp only [reveal,independent,weight]
  rw [mul_left_comm,ht,mul_assoc]

/-- Conditional exposure with the missed-slot law on all future coordinates.
There is no division by the path weight, even after a hit. -/
theorem exposure_id :
    test P H w f S x = weight P H w S x * (reveal (tilted P H h) S x).mean f := by
  simp only [test,mean,Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← mul_assoc,tilt_atom P H h,mul_assoc]

theorem test_martingale (j : ι) (hj : j ∉ S) :
    (P j).mean (fun a => test P H w f (insert j S) (Function.update x j a)) =
      test P H w f S x := tower P S x j hj _

include h in
theorem outside {I : Finset ι} (hf : Depends I f) (hf0 : ∀ z, 0 ≤ f z)
    (j : ι) (hj : j ∉ S) (hn : j ∉ I) (a : Ω j) :
    test P H w f (insert j S) (Function.update x j a) =
      test P H w f S x * factor P H j a := by
  rw [exposure_id P H h,exposure_id P H h,weight_insert P H w S x j hj,
    irrelevant _ _ _ hf hf0 j hj hn a]
  ring


omit [Fintype ι] [DecidableEq ι] in
include h in
theorem factor_mean (j : ι) : (P j).mean (factor P H j) = 1 := by
  have ht := (tilted P H h j).norm
  simp only [tilt_mass] at ht
  exact ht

omit [Fintype ι] [DecidableEq ι] in
include h in
theorem factor_variation (j : ι) :
    (P j).mean (fun a => |factor P H j a - 1|) = 2 * q P H j := by
  have he : (fun a => |factor P H j a - 1|) =
      fun a => 2 * (if H j a then (1:ℝ) else 0) + (factor P H j a - 1) := by
    funext a
    by_cases e : H j a
    · simp [factor,e]; norm_num
    have hd : 1 ≤ (1 - q P H j)⁻¹ :=
      (one_le_inv₀ (sub_pos.mpr (h j))).mpr (sub_le_self _ (q_nonneg P H j))
    simp [factor,e,abs_of_nonneg (sub_nonneg.mpr hd)]
  rw [he,plus,scale,minus,factor_mean P H h,mean_const,sub_self,add_zero]
  rfl

include h in
theorem outside_variation {I : Finset ι} (hf : Depends I f) (hf0 : ∀ z, 0 ≤ f z)
    (hw : 0 ≤ w) (j : ι) (hj : j ∉ S) (hn : j ∉ I) :
    (P j).mean (fun a => |test P H w f (insert j S) (Function.update x j a) -
      test P H w f S x|) = 2 * q P H j * test P H w f S x := by
  have he (a : Ω j) :
      |test P H w f (insert j S) (Function.update x j a) - test P H w f S x| =
        test P H w f S x * |factor P H j a - 1| := by
    rw [outside P H h w f S x hf hf0 j hj hn,← mul_sub_one,abs_mul,
      abs_of_nonneg (test_nonneg _ _ _ _ _ _ hw hf0)]
  simp_rw [he]
  rw [scale,factor_variation P H h,mul_comm]

include h in
theorem test_variation {I : Finset ι} (hf : Depends I f) (hf0 : ∀ z, 0 ≤ f z)
    (hw : 0 ≤ w) (j : ι) (hj : j ∉ S) :
    (P j).mean (fun a => |test P H w f (insert j S) (Function.update x j a) -
      test P H w f S x|) ≤ 2 * ((if j ∈ I then 1 else 0) + q P H j) * test P H w f S x := by
  by_cases hn : j ∈ I
  · have h0 := test_nonneg P H w f S x hw hf0
    have he (a : Ω j) := (abs_sub _ _).trans_eq
      (congrArg₂ (· + ·) (abs_of_nonneg (test_nonneg P H w f (insert j S)
        (Function.update x j a) hw hf0)) (abs_of_nonneg h0))
    refine ((P j).mono he).trans ?_
    rw [plus,test_martingale P H w f S x j hj,mean_const,ite_eq_left hn]
    nlinarith [mul_nonneg (q_nonneg P H j) h0]
  rw [outside_variation P H h w f S x hf hf0 hw j hj hn,ite_eq_right hn,zero_add]

/-- Conditional probability comparison for any event supported on at most six
coordinates, with an explicit sufficient maximum hit probability. -/
theorem six_coordinates {I : Finset ι} (hf : Depends I f) (hf0 : ∀ z, 0 ≤ f z)
    (hi : I.card ≤ 6) (hb : ∀ i ∈ I, q P H i ≤ 1/10) :
    (reveal (tilted P H h) S x).mean f ≤ 2 * (reveal P S x).mean f := by
  have hm (i : ι) (him : i ∈ I) (a : Ω i) :
      (tilted P H h i).mass a ≤ 10/9 * (P i).mass a := by
    rw [tilt_mass,mul_comm]
    apply mul_le_mul_of_nonneg_right _ ((P i).nonneg a)
    unfold factor
    split
    · norm_num
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (h i))]
    linarith [hb i him]
  refine (reveal_compare _ S x x P hf hf0 (fun _ _ => rfl) (fun _ => 10/9)
    (by intro; norm_num) hm).trans (mul_le_mul_of_nonneg_right ?_ (ge_zero _ hf0))
  rw [prod_const]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10/9)
    ((card_le_card (sdiff_subset (s := I) (t := S))).trans hi)).trans (by norm_num)

end LinearCycles.Law
end
