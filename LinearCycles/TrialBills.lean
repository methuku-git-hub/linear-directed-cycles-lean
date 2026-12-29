module

public import LinearCycles.TrialCharges

/-! Expected charges obtained by summing the corresponding proposal probabilities against the fixed pin weights. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}

namespace Trial
variable (h : D.Trial s p) (ht : D.Pins T N)

omit [Fintype I] in
theorem bill_mean (T : I → V → ℝ) (i : I) (H : I → V → Prop) (l : I) :
    (h.law l).mean (D.bill T i H l) =
      ∑ v, T i v * if H l v then (h.law l).prob (fun a => v ∈ D.offered l a) else 0 := by
  have e (a : Option (Ω l)) :
      D.bill T i H l a = ∑ v, T i v * if H l v then
          Law.flag (fun a => v ∈ D.offered l a) a else 0 := by
    rw [bill,← show univ.filter (· ∈ D.offered l a) = D.offered l a by ext; simp,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ D.offered l a <;> by_cases hg : H l v <;> simp [Law.flag,hv,hg]
  rw [show D.bill T i H l = _ from funext e,Law.sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : H l v <;> simp only [hv,↓reduceIte,Law.scale,Law.mean_const]
  rfl

include ht in
theorem bill_bound (i : I) (H : I → V → Prop)
    (hm : 0 ≤ μ) (hc : ∀ v, (∑ l, if H l v then
      (h.law l).prob (fun a => v ∈ D.offered l a) else 0) ≤ μ) :
    ∑ l, (h.law l).mean (D.bill T i H l) ≤ μ*endCount N := by
  simp_rw [h.bill_mean]
  rw [sum_comm,mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.row i) hm)
  rw [Finset.sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hc v) (ht.nn i v)

include ht in
theorem end_mean (hs : D.Capped s T) (i : I) (H : I → V → Prop)
    (he : ∀ l v, H l v → v ∈ D.ends l) :
    ∑ l, (h.law l).mean (D.bill T i H l) ≤ 2*p*pinCap N * endCount N := by
  have hp := h.pos
  refine h.bill_bound ht i H (by unfold pinCap; positivity) fun v => le_trans ?_ (h.end_visits hs ht v)
  refine sum_le_sum fun l _ => ?_
  by_cases hh : H l v
  · rw [ite_eq_left hh,ite_eq_left (he _ _ hh)]
  rw [ite_eq_right hh]
  split <;> [exact ((h.law l).prob_range _).1; exact le_rfl]

def Sparse := ∀ v, Rejection.labelLoad h.law D.offered v ≤ p

include ht in
theorem weak_mean (hp : h.Sparse) (i : I) :
    ∑ l, (h.law l).mean (D.weakPay T i l) ≤ p*endCount N := by
  refine h.bill_bound ht i (D.weakHit i) h.pos.le fun v => le_trans ?_ (hp v)
  refine sum_le_sum fun l _ => ?_
  split <;> [exact le_rfl; exact ((h.law l).prob_range _).1]

include ht in
theorem full_mean (hs : D.Capped s T) (hp : h.Sparse) (δ : ℝ) (i : I) :
    ∑ l, (h.law l).mean (D.charge T δ i l) ≤ (2*p*pinCap N+p)*endCount N := by
  have he := h.end_mean ht hs i (D.high T δ i) (fun _ _ hv => hv.2.1)
  rw [add_mul]
  refine le_trans ?_ (add_le_add he (h.weak_mean ht hp i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [← Law.plus]
  exact le_of_eq (Law.congr _ fun a _ => charge_split D T δ i l a)

end Trial

end Lists

end LinearCycles.ListChoice
end
