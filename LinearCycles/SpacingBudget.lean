module

public import LinearCycles.TagSpacing
public import LinearCycles.LengthLoss

/-! A finite order-independent bound on the total charge from spacing.
A twentieth-power tag tail already suffices for this calculation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} (B : Finset ℕ) (tag : A → ℕ) {n k : ℕ}
variable [Fintype A] (P : Law A)

theorem one_price (H N : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    (∑ n ∈ Icc 2 N, if n ≤ H^10+2 then (n:ℝ)*((n:ℝ)^3*(4*p)^3) else 0) ≤
      ((H:ℝ)^10+2)^5 * (4*p)^3 := by
  let m := H^10+2
  let S := (Icc 2 N).filter fun i => i ≤ m
  have hs : S ⊆ Icc 1 m := by
    intro i hi
    simp only [S,mem_filter,mem_Icc] at hi ⊢
    omega
  have hm : (S.card:ℝ) ≤ m := by exact_mod_cast (by simpa using card_le_card hs : S.card ≤ m)
  rw [← sum_filter]
  calc
    _ ≤ ∑ _ ∈ S, (m:ℝ)*((m:ℝ)^3*(4*p)^3) := by
      apply sum_le_sum
      intro i hi
      have he : (i:ℝ) ≤ m := by exact_mod_cast (mem_filter.mp hi).2
      gcongr
    _ ≤ (m:ℝ)*((m:ℝ)*((m:ℝ)^3*(4*p)^3)) := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
    _ = _ := by unfold m; push_cast; ring

theorem total_price (N : ℕ) :
    ∑ n ∈ Icc 2 N, (n:ℝ) * tag_price B tag P n ≤
      ∑ H ∈ B, ((H:ℝ)^10+2)^5 * (4*P.prob (large tag H))^3 := by
  simp only [tag_price,active,sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_le_sum fun H _ => one_price H N _ (P.prob_range _).1

theorem tag_power {H : ℕ} (hh : 1 ≤ H) {p : ℝ} (hp : 0 ≤ p)
    (hu : p ≤ 2/(H:ℝ)^20) :
    ((H:ℝ)^10+2)^5 * (4*p)^3 ≤ 124416 * (1/(H:ℝ)^2) := by
  have hm : (1:ℝ) ≤ H := by exact_mod_cast hh
  have h₀ : 0 < (H:ℝ) := by linarith
  calc
    _ ≤ (3*(H:ℝ)^10)^5 * (4*(2/(H:ℝ)^20))^3 := by
      have h₁ : (H:ℝ)^10+2 ≤ 3*(H:ℝ)^10 := by linarith [one_le_pow₀ (n := 10) hm]
      gcongr
    _ = 124416 * (1/(H:ℝ)^10) := by field_simp; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm (by decide))) (by norm_num)

theorem spacing_budget (N m : ℕ) (hm : 1 ≤ m) (hl : ∀ H ∈ B, m < H)
    (hp : ∀ H ∈ B, P.prob (large tag H) ≤ 2/(H:ℝ)^20) :
    ∑ n ∈ Icc 2 N, (n:ℝ) * tag_price B tag P n ≤ 124416 * (1/(m:ℝ)) := by
  refine (total_price B tag P N).trans ?_
  have he := Kernel.length_loss (len := fun i : B => i.val)
    (w := fun i : B => 1/(i.val:ℝ)^2) Subtype.val_injective hm
    (fun i => hl _ i.property) (fun _ => le_rfl)
  have hx : ∑ i ∈ B, 1/(i:ℝ)^2 ≤ 1/(m:ℝ) :=
    (sum_finset_coe (fun i : ℕ => 1/(i:ℝ)^2) B).symm.trans_le he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 124416))
  rw [Finset.mul_sum]
  exact sum_le_sum fun H h => tag_power (hm.trans (hl H h).le) (P.prob_range _).1 (hp H h)

end LinearCycles.Intervals
end
