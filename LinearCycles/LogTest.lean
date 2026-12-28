module

public import LinearCycles.Divergence

/-! Variational estimates on finite probability spaces. The test
can vanish away from the support of the observed law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}

variable {P Q : Law A} {f : A → ℝ}

theorem log_test (P Q : Law A) (hc : AC P.mass Q.mass) (hf : ∀ x, 0 ≤ f x)
    (hp : AC P.mass f) (hm : Q.mean f ≤ 1) :
    P.mean (fun x => log (f x)) ≤ cost P.mass Q.mass := by
  have he (x : A) : P.mass x * log (f x) ≤
      P.mass x * log (P.mass x / Q.mass x) + (Q.mass x * f x - P.mass x) := by
    by_cases hx : P.mass x = 0
    · simp [hx,mul_nonneg (Q.nonneg _) (hf _)]
    have ha := lt_of_le_of_ne (P.nonneg _) (Ne.symm hx)
    have hb := lt_of_le_of_ne (Q.nonneg _) (Ne.symm (hc x hx))
    have hh := lt_of_le_of_ne (hf _) (Ne.symm (hp x hx))
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < Q.mass x * f x / P.mass x)
    rw [log_div (by positivity) hx,log_mul hb.ne' hh.ne'] at hlog
    have h' := mul_le_mul_of_nonneg_left hlog ha.le
    rw [mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hx] at h'
    rw [log_div hx hb.ne']
    linarith
  have h := sum_le_sum (s := univ) fun x _ => he x
  rw [sum_add_distrib,sum_sub_distrib,P.norm] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr hm))

theorem log_upper (P Q : Law A) (hc : AC P.mass Q.mass)
    (hf : ∀ x, P.mass x ≠ 0 → P.mass x ≤ f x * Q.mass x) :
    cost P.mass Q.mass ≤ P.mean (fun x => log (f x)) := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : P.mass x = 0
  · simp [hx]
  have ha := lt_of_le_of_ne (P.nonneg _) (Ne.symm hx)
  have hb := lt_of_le_of_ne (Q.nonneg _) (Ne.symm (hc x hx))
  exact mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) ((div_le_iff₀ hb).mpr (hf x hx))) ha.le

theorem score_upper {g : A → ℝ} (P Q : Law A) (hc : AC P.mass Q.mass)
    (hf : ∀ x, P.mass x ≠ 0 → P.mass x ≤ exp (g x) * Q.mass x) :
    cost P.mass Q.mass ≤ P.mean g := by
  simpa only [log_exp] using log_upper P Q hc hf

theorem log_product {I : Type} (P Q : Law A) (hc : AC P.mass Q.mass)
    (S : Finset I) (F : I → A → ℝ) (hf : ∀ i ∈ S, ∀ x, 0 ≤ F i x)
    (hp : ∀ i ∈ S, AC P.mass (F i)) (hm : Q.mean (fun x => ∏ i ∈ S, F i x) ≤ 1) :
    (∑ i ∈ S, P.mean (fun x => log (F i x))) ≤ cost P.mass Q.mass := by
  refine le_trans (le_of_eq ?_) (log_test P Q hc
    (fun x => prod_nonneg (fun i hi => hf i hi x))
    (fun x hx => prod_ne_zero_iff.mpr fun i hi => hp i hi x hx) hm)
  rw [← P.sum S (fun x i => log (F i x))]
  exact P.congr fun x hx => (log_prod (fun i hi => hp i hi x hx)).symm

end LinearCycles.Info
end
