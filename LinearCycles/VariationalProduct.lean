module

public import LinearCycles.ObservedInfo
public import LinearCycles.CountMoment
public import LinearCycles.WeightedCut

/-! Charge several observed divergences by a single exponential test.
The underlying expectation is under the original unweighted trajectory law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}

open Cuts
variable {I : Type} {S : Finset I} {P : Law A} {F : I → A → B} {M : I → Law B}
    {U : A → ℝ} {a d : ℝ} {L i : ℕ} {Y : A → ℕ → ℝ}

theorem weight_exp (hd : 0 < d) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x)
    (he : P.mean f ≤ exp a) :
    (weighted P Y L d i).mean f ≤ exp (a + log (1/wbar P Y L d i)) := by
  have hh := wbar_pos P Y L d i
  rw [exp_add,exp_log (by positivity),← mul_div_assoc,mul_one,le_div_iff₀ hh,mul_comm,
    weighted_mean]
  exact le_trans (P.mono (fun x => mul_le_of_le_one_left (hf _) (weight_le _ _ _ hd))) he

theorem test_cost (P : Law A) (S : Finset I) (F : I → A → B) (M : I → Law B)
    (hc : ∀ i ∈ S, AC (push P (F i)).mass (M i).mass)
    (hm : P.mean (fun x => exp (-U x) * ∏ i ∈ S, ratio P (F i) (M i) x) ≤ exp a) :
    ∑ i ∈ S, cost (push P (F i)).mass (M i).mass ≤ a + P.mean U := by
  let H (x : A) := ∑ i ∈ S, log (ratio P (F i) (M i) x)
  have he : P.mean (fun x => exp (H x - U x)) ≤ exp a := by
    refine le_trans (le_of_eq (P.congr ?_)) hm
    intro x hx
    unfold H
    rw [sub_eq_add_neg,add_comm,exp_add,exp_sum]
    congr 1
    refine prod_congr rfl (fun i hi => exp_log ?_)
    exact (ratio_nn _ _ _ _).lt_of_ne (ratio_ac _ _ _ (hc i hi) _ hx).symm
  have hh := Intervals.mean_log P (exp_pos _) he
  rw [log_exp,P.minus] at hh
  unfold H at hh
  rw [P.sum] at hh
  simp_rw [cost_eq]
  linarith

theorem test_weighted (hd : 0 < d)
    (hc : ∀ j ∈ S, AC (push (weighted P Y L d i) (F j)).mass (M j).mass)
    (hm : P.mean (fun x => exp (-U x) * ∏ j ∈ S,
      ratio (weighted P Y L d i) (F j) (M j) x) ≤ exp a) :
    let Q := weighted P Y L d i
    ∑ j ∈ S, cost (push Q (F j)).mass (M j).mass ≤
      a + log (1/wbar P Y L d i) + Q.mean U := by
  exact test_cost _ _ _ _ hc (weight_exp hd (fun _ => mul_nonneg (exp_pos _).le
    (prod_nonneg fun _ _ => ratio_nn _ _ _ _)) hm)

end LinearCycles.Info
end
