module

public import LinearCycles.CutCharges

/-! Sufficient conditions for a reduction of row and column weights to preserve the bound on total cost. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Charges
variable {R C : Type} [Fintype R] [Fintype C] {D E : Charges R C} {k : Cut R C}
    {r : R} {c : C} {w : R → ℝ} {b : C → ℝ} {η : ℝ}

namespace Reduced
variable (h : D.Reduced E)
include h

omit [Fintype R] [Fintype C] in
theorem direct_le (r : R) : E.net.direct r ≤ D.net.direct r :=
  (le_add_of_nonneg_right (mul_nonneg (h.lost_nn r) (h.old.price r))).trans (h.direct r)

omit [Fintype R] [Fintype C] in
theorem link_le (r : R) (c : C) : E.net.link r c ≤ D.net.link r c :=
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (h.lost_nn r) (h.old.col c))
    (h.old.rate r c))).trans (h.link r c)

theorem direct_total (hp : ∀ r, 0 < D.lost E r → 1 ≤ D.price r) :
    E.net.total ≤ D.net.total := by
  refine Capacity.total_drop h.new.net h.lost_nn (row_eq _ _) (Capacity.direct_drop
    (fun r => (row_eq _ _ r).le) ?_ h.link_le h.column)
  intro r
  rcases (h.lost_nn r).eq_or_lt with he|he
  · rw [← he,add_zero]
    exact h.direct_le _
  exact (add_le_add le_rfl (le_mul_of_one_le_right he.le (hp r he))).trans (h.direct r)

omit [Fintype R] in
theorem rectangle_link (hb : ∀ c, 0 ≤ b c) (hc : ∀ c, E.col c + b c ≤ D.col c)
    (hp : 0 < ∑ c, b c) (hl : ∀ r c, 0 < D.lost E r → 0 < b c →
      1 ≤ D.rate r c * (∑ c, b c)) (r : R) (c : C) :
    E.net.link r c + D.lost E r * b c / (∑ c, b c) ≤ D.net.link r c := by
  refine le_trans (add_le_add le_rfl ?_) (h.link r c)
  rcases (h.lost_nn r).eq_or_lt with he|he
  · simp [← he]
  rcases (hb c).eq_or_lt with ht|ht
  · rw [← ht,mul_zero,zero_div]
    exact mul_nonneg (mul_nonneg he.le (h.old.col _)) (h.old.rate _ _)
  have hu := (le_add_of_nonneg_left (h.new.col c)).trans (hc c)
  rw [div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left hu he.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left (hl r c he ht) (mul_nonneg he.le (h.old.col c))])

theorem rectangle_total (hb : ∀ c, 0 ≤ b c) (hc : ∀ c, E.col c + b c ≤ D.col c)
    (hf : ∀ c, 0 < b c → η ≤ D.fee c)
    (hp : 0 < ∑ c, b c) (hu : ∑ r, D.lost E r ≤ η * ∑ c, b c)
    (hl : ∀ r c, 0 < D.lost E r → 0 < b c → 1 ≤ D.rate r c * (∑ c, b c)) :
    E.net.total ≤ D.net.total := by
  refine Capacity.total_drop h.new.net h.lost_nn (row_eq _ _) (Capacity.rectangle_drop
    h.lost_nn hb hp hu (fun r => (row_eq _ _ r).le) h.direct_le
      (h.rectangle_link hb hc hp hl) ?_)
  intro c
  rcases (hb c).eq_or_lt with he|he
  · rw [← he,mul_zero,add_zero]
    exact h.column _
  simp only [net,h.fee]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hf c he) he.le)).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hc c) (h.old.fee c))

end Reduced
end Charges

end LinearCycles.ListChoice
end
