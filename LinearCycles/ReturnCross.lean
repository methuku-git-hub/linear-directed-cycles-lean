module

public import LinearCycles.ReturnContraction

/-! For one specified site, control the product of two visits separated by a long stretch on either side. A whole intervening constituent contributes through its entry bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

structure Bounds (P : Paths X K A) (f : A → Counts) (M δ : ℝ) : Prop where
  seen : P.bill (fun z => (f z).seen) ≤ M
  wide : ∀ u v, P.measure (fun z => (f z).wide) u v ≤ M*δ
  front : ∀ u, row (P.measure (fun z => (f z).front)) u ≤ M*δ
  back : ∀ v, col (P.measure (fun z => (f z).back)) v ≤ M*δ
  cost : P.bill (fun z => (f z).cost) ≤ M*δ

variable {P : Paths X K A} {Q : Paths X L B}
  {f : A → Counts} {g : B → Counts}

def seen (f : A → Counts) := fun z => (f z).seen
def front (f : A → Counts) := fun z => (f z).front
def back (f : A → Counts) := fun z => (f z).back
def wide (f : A → Counts) := fun z => (f z).wide
def cost (f : A → Counts) := fun z => (f z).cost

namespace Bounds
variable (h : Bounds P f M δ) (k : Bounds Q g M δ) (ha : 0 ≤ M * δ)
include h k ha

theorem extended_front (u : V) :
    row ((P.join Q).measure (productCost (Returns.wide f) (Returns.seen g))) u ≤ M*δ*M := by
  rw [product_row]
  exact sum_left ha (h.wide u) (fun v => sum_nonneg fun w _ =>
    Q.measure_nn (fun z => (g z).seen_nn) v w) k.seen

theorem extended_back (v : V) :
    col ((P.join Q).measure (productCost (Returns.seen f) (Returns.wide g))) v ≤ M*M*δ := by
  rw [product_col,mul_assoc]
  have he : ∑ u, col (P.measure (Returns.seen f)) u ≤ M :=
    by unfold col; rw [sum_comm]; exact h.seen
  exact sum_right ha (fun i => k.wide i v) (fun y => sum_nonneg fun w _ =>
    P.measure_nn (fun z => (f z).seen_nn) w y) he

theorem left_cross :
    (P.join Q).bill (productCost (Returns.back f) (Returns.seen g)) ≤ M*δ*M := by
  rw [product_bill]
  exact sum_left ha h.back (fun y => sum_nonneg fun w _ =>
    Q.measure_nn (fun z => (g z).seen_nn) y w) k.seen

theorem right_cross :
    (P.join Q).bill (productCost (Returns.seen f) (Returns.front g)) ≤ M*M*δ := by
  rw [product_bill,mul_assoc]
  have he : ∑ u, col (P.measure (Returns.seen f)) u ≤ M :=
    by unfold col; rw [sum_comm]; exact h.seen
  exact sum_right ha k.front (fun y => sum_nonneg fun w _ =>
    P.measure_nn (fun z => (f z).seen_nn) w y) he

end Bounds

end Returns
end LinearCycles.Sampling
end
