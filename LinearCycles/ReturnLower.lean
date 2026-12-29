module

public import LinearCycles.ReturnLabels

/-! Lower bounds from a distinguished constituent. Its wide span makes visits to the left and right contribute to opposite ends of the count. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V : Type} {m : ℕ} {i j : Fin m} {a b k r d : ℕ} {v : V} {δ x y : ℝ}
namespace Returns

namespace Counts
variable (p q t : Counts)

theorem left_seen : p.seen ≤ (p.add q).seen := le_add_of_nonneg_right q.seen_nn
theorem right_seen : q.seen ≤ (p.add q).seen := le_add_of_nonneg_left p.seen_nn
theorem left_cost : p.cost ≤ (p.add q).cost :=
  ((le_add_of_nonneg_right q.cost_nn).trans (le_add_of_nonneg_right
    (mul_nonneg p.back_nn q.seen_nn))).trans (le_add_of_nonneg_right (mul_nonneg p.seen_nn q.front_nn))
theorem right_cost : q.cost ≤ (p.add q).cost :=
  ((le_add_of_nonneg_left p.cost_nn).trans (le_add_of_nonneg_right
    (mul_nonneg p.back_nn q.seen_nn))).trans (le_add_of_nonneg_right (mul_nonneg p.seen_nn q.front_nn))

theorem from_left : p.back * q.seen ≤ (p.add q).cost :=
  (le_add_of_nonneg_left (add_nonneg p.cost_nn q.cost_nn)).trans
    (le_add_of_nonneg_right (mul_nonneg p.seen_nn q.front_nn))

theorem from_right : p.seen * q.front ≤ (p.add q).cost :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg p.cost_nn q.cost_nn)
    (mul_nonneg p.back_nn q.seen_nn))

theorem left_front : p.front ≤ (p.add q).front :=
  (le_add_of_nonneg_right q.front_nn).trans (le_add_of_nonneg_right (mul_nonneg p.wide_nn q.seen_nn))

theorem right_front : q.front ≤ (p.add q).front :=
  (le_add_of_nonneg_left p.front_nn).trans (le_add_of_nonneg_right (mul_nonneg p.wide_nn q.seen_nn))

theorem left_back : p.back ≤ (p.add q).back :=
  (le_add_of_nonneg_right q.back_nn).trans (le_add_of_nonneg_right (mul_nonneg p.seen_nn q.wide_nn))

theorem right_back : q.back ≤ (p.add q).back :=
  (le_add_of_nonneg_left p.back_nn).trans (le_add_of_nonneg_right (mul_nonneg p.seen_nn q.wide_nn))

theorem wide_front (hp : 1 ≤ p.wide) : q.seen ≤ (p.add q).front :=
  (le_mul_of_one_le_left q.seen_nn hp).trans (le_add_of_nonneg_left (add_nonneg p.front_nn q.front_nn))

theorem wide_back (hq : 1 ≤ q.wide) : p.seen ≤ (p.add q).back :=
  (le_mul_of_one_le_right p.seen_nn hq).trans (le_add_of_nonneg_left (add_nonneg p.back_nn q.back_nn))

theorem bypass (hq : 1 ≤ q.wide) : p.seen * t.seen ≤ (p.add (q.add t)).cost :=
  (mul_le_mul_of_nonneg_left (q.wide_front t hq) p.seen_nn).trans (from_right _ _)

theorem charged {z : ℝ} (hδ : 0 ≤ δ) (hp : δ ≤ x) (hq : δ ≤ y) (hc : x*y ≤ z) : δ^2 ≤ z :=
  (sq _).trans_le ((mul_le_mul hp hq hδ (hδ.trans hp)).trans hc)

end Counts

end Returns
end LinearCycles.Sampling
end
