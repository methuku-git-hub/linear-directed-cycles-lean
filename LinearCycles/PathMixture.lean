module

public import LinearCycles.PathCosts

/-! Keep track of the outcome of the fair coin choosing between two transition laws. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Paths
variable (P : Paths X K A) (Q : Paths X L B)

def coinValue (u v : V) (z : A ⊕ B) := Sum.elim (P.value u v) (Q.value u v) z / 2

theorem coin_sum (u v : V) : ∑ z, P.coinValue Q u v z = mix P.total Q.total u v := by
  simp only [coinValue,← Finset.sum_div,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,total,mix]

def coin : Paths X (mix K L) (A ⊕ B) where
  st := mix_stochastic P.st Q.st
  value := P.coinValue Q
  nonneg u v := by
    rintro (a|b)
    · exact div_nonneg (P.nonneg _ _ _) (by norm_num)
    exact div_nonneg (Q.nonneg _ _ _) (by norm_num)
  cap u v := by
    rw [P.coin_sum]
    exact div_le_div_of_nonneg_right (add_le_add (P.total_le u v) (Q.total_le u v)) (by norm_num)
  invariant g u v := by
    rw [P.coin_sum,P.coin_sum,mix,mix]
    simp only [total,P.invariant g,Q.invariant g]

theorem coin_loss : (P.coin Q).loss = (P.loss + Q.loss)/2 := by
  have he (u v : V) : mix K L u v - (P.coin Q).total u v =
      ((K u v - P.total u v) + (L u v - Q.total u v))/2 := by
    change mix K L u v - (∑ z, P.coinValue Q u v z) = _
    rw [P.coin_sum,mix,mix]
    ring
  simp only [loss,he,← Finset.sum_div,sum_add_distrib]

theorem coin_bill (f : A → ℝ) (g : B → ℝ) :
    (P.coin Q).bill (Sum.elim f g) = (P.bill f + Q.bill g)/2 := by
  have he (u v : V) : (P.coin Q).measure (Sum.elim f g) u v =
      (P.measure f u v + Q.measure g u v)/2 := by
    simp only [measure,Fintype.sum_sum_type,coin,coinValue,Sum.elim_inl,Sum.elim_inr,
      div_mul_eq_mul_div,← Finset.sum_div,add_div]
  simp only [bill,he,← Finset.sum_div,sum_add_distrib]

end Paths

end LinearCycles.Sampling
end
