module

public import LinearCycles.Patterns
public import LinearCycles.Local

/-! Summing local lemma charges by record size. Each additional
location takes a constant part of the available exponent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open Real Finset
open scoped Classical

theorem geometric (n : ℕ) :
    (∑ s ∈ Icc 1 n, exp (-4*(s:ℝ))) ≤ (1 - exp (-4*(n:ℝ)))/4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_succ,mul_add,mul_one,exp_add]
    have hx : exp (-4) ≤ 1/5 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 4])
    linarith [mul_le_mul_of_nonneg_left hx (exp_pos (-4*(n:ℝ))).le]

variable {I : Type} (d : I → ℕ)

def bill (R : ℝ) (i : I) := exp (-(R+4)*d i)

theorem total_bill (R : ℝ) (M : Finset I) (hd : ∀ i ∈ M, 0 < d i)
    (hc : ∀ n, ((M.filter (fun i => d i = n)).card : ℝ) ≤ exp (R*n)) :
    ∑ i ∈ M, bill d R i ≤ 1/4 := by
  let m := M.sup d
  have hm : ∀ i ∈ M, d i ∈ Icc 1 m := fun i hi => mem_Icc.mpr ⟨hd i hi,le_sup hi⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ n ∈ Icc 1 m, exp (-4*(n:ℝ))) ?_
    ((geometric m).trans (by linarith [exp_pos (-4*(m:ℝ))]))
  apply sum_le_sum
  intro n _
  have he : (∑ i ∈ M with d i = n, bill d R i) =
      ∑ _i ∈ M with d _i = n, exp (-(R+4)*n) := by
    apply sum_congr rfl
    intro i hi
    rw [bill,(mem_filter.mp hi).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hc n) (exp_pos _).le).trans_eq (by
    rw [← exp_add]; congr 1; ring)

theorem charge_bound {x : ℝ} (h : x ≤ 1/2) (hx : 0 ≤ x) : exp (-(2*x)) ≤ 1-x := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (2*x)) (by linarith : 0 ≤ 1-x)
  nlinarith

theorem product_bill {R : ℝ} (hr : 0 ≤ R) (hd : ∀ i, 0 < d i)
    (T : Finset I) (i : I) (hs : ∑ j ∈ T, bill d R j ≤ d i / 4) :
    exp (-(R+5)*d i) ≤ bill d R i * ∏ j ∈ T, (1-bill d R j) := by
  have hp (j) : bill d R j ≤ 1/2 := by
    have h₁ : (1:ℝ) ≤ d j := by exact_mod_cast hd j
    rw [bill,neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by nlinarith [add_one_le_exp ((R+4)*d j)])
  have hu : (∏ j ∈ T, exp (-(2*bill d R j))) ≤ ∏ j ∈ T, (1-bill d R j) :=
    prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun j _ => charge_bound (hp j) (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (exp_pos _).le)
  rw [bill,← exp_sum,← exp_add,sum_neg_distrib,← Finset.mul_sum,exp_le_exp]
  linarith [Nat.cast_nonneg (α := ℝ) (d i)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

theorem choice_by_size [Fintype I] {V : Type} (R : ℝ) (hr : 0 ≤ R)
    (A : I → (∀ i, Ω i) → Prop) (S : I → Finset ι)
    (hs : ∀ i x y, Agree (S i) x y → (A i x ↔ A i y))
    (L : I → Finset V) (M : V → Finset I)
    (hn : ∀ i j, j ≠ i → (∀ v ∈ L i, j ∉ M v) → Disjoint (S i) (S j))
    (hd : ∀ i, 0 < d i) (hl : ∀ i, (L i).card ≤ d i)
    (hm : ∀ v n, (((M v).filter (fun i => d i = n)).card : ℝ) ≤ exp (R*n))
    (hp : ∀ i, (independent P).prob (A i) ≤ exp (-(R+5)*d i)) :
    ∃ x, ∀ i, ¬A i x := by
  let N := fun i => (L i).biUnion M
  have he (i) : ∑ j ∈ N i, bill d R j ≤ d i / 4 := by
    refine (Tour.sum_charge (L i) M _ (fun _ => (exp_pos _).le)).trans ?_
    refine (sum_le_sum (fun v _ => total_bill d R (M v)
      (fun j _ => hd j) (hm v))).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl i) (by norm_num)
  have hu (i) : bill d R i < 1 := by
    unfold bill
    rw [exp_lt_one_iff,neg_mul,neg_lt_zero]
    have := hd i
    positivity
  refine local_choice P A S N hs ?_ _ (fun _ => (exp_pos _).le) hu
    (fun i => (hp i).trans (product_bill d hr hd (N i) i (he i)))
  exact fun i j hj hn' => hn i j hj fun v hv h => hn' (mem_biUnion.mpr ⟨v,hv,h⟩)

end LinearCycles.Law
end
