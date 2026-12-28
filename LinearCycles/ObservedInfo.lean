module

public import LinearCycles.LogTest

/-! Projecting a finite law and charging log likelihood ratios of
several observations simultaneously. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}

def push (P : Law A) (F : A → B) : Law B where
  mass b := ∑ x, if F x = b then P.mass x else 0
  nonneg b := sum_nonneg fun x _ => by split; exact P.nonneg x; exact le_rfl
  norm := by rw [sum_comm]; simp [P.norm]

theorem transfer (P : Law A) (F : A → B) (g : B → ℝ) :
    (push P F).mean g = P.mean (fun x => g (F x)) := by
  simp only [push,Law.mean,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem has_mass (P : Law A) (F : A → B) (x : A) (hx : P.mass x ≠ 0) :
    (push P F).mass (F x) ≠ 0 := by
  have h : P.mass x ≤ (push P F).mass (F x) := by
    simp only [push,← sum_filter]
    exact single_le_sum (f := P.mass) (fun y _ => P.nonneg y)
      (mem_filter.mpr ⟨mem_univ x,rfl⟩)
  exact ne_of_gt ((lt_of_le_of_ne (P.nonneg x) (Ne.symm hx)).trans_le h)

theorem push_ac {P Q : Law A} (hc : AC P.mass Q.mass) (F : A → B) :
    AC (push P F).mass (push Q F).mass := by
  intro b hb
  simp only [push,← sum_filter] at hb
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hb
  rw [← (mem_filter.mp hx).2]
  exact has_mass Q F x (hc x h)

def ratio (P : Law A) (F : A → B) (R : Law B) (x : A) :=
  (push P F).mass (F x) / R.mass (F x)

theorem ratio_nn (P : Law A) (F : A → B) (R : Law B) (x : A) : 0 ≤ ratio P F R x :=
  div_nonneg ((push P F).nonneg _) (R.nonneg _)

theorem ratio_ac (P : Law A) (F : A → B) (R : Law B) (h : AC (push P F).mass R.mass) :
    AC P.mass (ratio P F R) := by
  intro x hx
  have hn := has_mass P F x hx
  exact div_ne_zero hn (h _ hn)

theorem cost_eq (P : Law A) (F : A → B) (R : Law B) :
    cost (push P F).mass R.mass = P.mean (fun x => log (ratio P F R x)) :=
  transfer P F (fun x => log ((push P F).mass x / R.mass x))

theorem project {P Q : Law A} (hc : AC P.mass Q.mass) (F : A → B) :
    cost (push P F).mass (push Q F).mass ≤ cost P.mass Q.mass := by
  rw [cost_eq]
  have he := push_ac (P := P) (Q := Q) hc F
  refine log_test P Q hc (ratio_nn _ _ _) (ratio_ac P F _ he) ?_
  rw [show ratio P F (push Q F) = fun x => (push P F).mass (F x) / (push Q F).mass (F x)
    from rfl,← transfer Q F (fun b => (push P F).mass b / (push Q F).mass b)]
  rw [Law.mean,← (push P F).norm]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : (push Q F).mass b = 0
  · simp [hb,(push P F).nonneg]
  exact (mul_div_cancel₀ _ hb).le

theorem charge_observations {P Q : Law A} (hc : AC P.mass Q.mass) {I : Type}
    (S : Finset I) (F : I → A → B) (R : I → Law B)
    (h : ∀ i ∈ S, AC (push P (F i)).mass (R i).mass)
    (hm : Q.mean (fun x => ∏ i ∈ S, ratio P (F i) (R i) x) ≤ 1) :
    ∑ i ∈ S, cost (push P (F i)).mass (R i).mass ≤ cost P.mass Q.mass := by
  simp_rw [cost_eq]
  exact log_product P Q hc S _ (fun _ _ => ratio_nn _ _ _)
    (fun i hi => ratio_ac _ _ _ (h i hi)) hm

end LinearCycles.Info
end
