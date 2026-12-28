module

public import LinearCycles.DyadicLaw
public import LinearCycles.SpacingBudget

/-! The graph-independent spacing estimate for the stated tag probabilities,
with an explicit bound on the expected tag size. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {B : Finset ℕ} {b H : ℕ}

def sizeOfMark {B : Finset ℕ} : Option B → ℕ
  | none => 0
  | some j => j.val

theorem tag_tail_eq (hm : markMass B b ≤ 1) (hh : 1 ≤ H) :
    (marks B b hm).prob (large sizeOfMark H) =
      ∑ j ∈ B.filter (fun i => H ≤ i), 1/(j:ℝ)^b := by
  rw [Law.prob_sum,Fintype.sum_option,sum_filter]
  have hne : ¬ large (sizeOfMark (B := B)) H none := Nat.not_le.mpr hh
  rw [ite_eq_right hne,zero_add]
  refine Eq.trans ?_ (sum_finset_coe (fun j : ℕ => if H ≤ j then 1/(j:ℝ)^b else 0) B)
  refine sum_congr rfl fun i _ => ?_
  by_cases he : H ≤ i.val <;> simp [large,sizeOfMark,marks,he]

theorem tag_tail (hm : markMass B b ≤ 1) (hB : Lacunary B) (hb : 1 ≤ b) (hh : 1 ≤ H) :
    (marks B b hm).prob (large sizeOfMark H) ≤ 2/(H:ℝ)^b := by
  rw [tag_tail_eq hm hh]
  exact dyadic_sum hb (fun i hi j hj => hB i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    hh (fun _ h => (mem_filter.mp h).2)

theorem mark_mean (hm : markMass B b ≤ 1) (hB : Lacunary B) (hb : 2 ≤ b) (hh : 1 ≤ H)
    (hl : ∀ i ∈ B, H ≤ i) :
    (marks B b hm).mean (fun i => (sizeOfMark i : ℝ)) ≤ 2/(H:ℝ)^(b-1) := by
  rw [Law.mean,Fintype.sum_option]
  change _ * ((0:ℕ):ℝ) + (∑ i : B, 1/(i.val:ℝ)^b * i.val) ≤ _
  rw [Nat.cast_zero,mul_zero,zero_add]
  refine le_trans (le_of_eq ?_) (dyadic_sum (by omega : 1 ≤ b-1) hB hh hl)
  refine (sum_finset_coe (fun j : ℕ => 1/(j:ℝ)^b * j) B).trans ?_
  apply sum_congr rfl
  intro j hj
  have hp : 0 < (j:ℝ) := by exact_mod_cast hh.trans (hl j hj)
  rw [show (j:ℝ)^b = (j:ℝ)^(b-1)*j by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

theorem dyadic_budget (hm : markMass B b ≤ 1) (hB : Lacunary B) (hb : 20 ≤ b)
    (N m : ℕ) (hh : 1 ≤ m) (hl : ∀ i ∈ B, m < i) :
    ∑ n ∈ Icc 2 N, (n:ℝ)*tag_price B sizeOfMark (marks B b hm) n ≤
      124416 * (1/(m:ℝ)) := by
  apply spacing_budget B _ _ _ _ hh hl
  intro i hi
  have hp : 1 ≤ i := hh.trans (hl i hi).le
  have he : (1:ℝ) ≤ i := by exact_mod_cast hp
  refine (tag_tail hm hB (by omega) hp).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) _)
    (pow_le_pow_right₀ he hb)

end LinearCycles.Intervals
end
