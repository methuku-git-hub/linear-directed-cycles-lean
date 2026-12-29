module

public import LinearCycles.PartStamps

/-! Count the exposed slots and positions of the two ends or a full short word, then add the prepared family bounds. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} {p : Plan} {g : Aut X} {x : List (Letters X p)} {i j a : ℕ}
namespace Constituent
variable (z : s.Constituent)

theorem exposed_width (b : s.Core) (h : StampScale r s.size) :
    ((b.left+b.right:ℕ):ℝ) ≤ shortCap s.size := by
  exact b.bounds.2.2.2.trans ((rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (s.length_le b.idx)) (by norm_num)).trans
    (rpow_le_rpow_of_exponent_le h.one (by norm_num)))

variable (hs : Sites.Scale (s.p.radius+3) D₂ s.size) (h : StampScale s.p.radius s.size)

include hs h in
theorem plain_card :
    (z.plain.card:ℝ) ≤ 2*shortCap s.size*(s.p.radius+4)+2 + (s.size:ℝ)^((201:ℝ)/20000) := by
  have bound {n : ℕ} {y : List (Letters X s.p)} (hn : (n:ℝ) ≤ 2*shortCap s.size) :
      ((stretch ht e y 0 n).card:ℝ) ≤ 2*shortCap s.size*(s.p.radius+4)+2 := by
    refine (Nat.cast_le.mpr stretch_size).trans ?_
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_right hn (by positivity)) (by norm_num)
  cases z with
  | short i hi y =>
    refine le_trans (bound ?_) (le_add_of_nonneg_right (by positivity))
    have hh : (len i.val:ℝ) < shortCap s.size := lt_of_not_ge hi
    linarith only [hh,h.positive]
  | tail y => exact (bound (s.tail_width h)).trans (le_add_of_nonneg_right (by positivity))
  | exterior b j =>
    rw [plain]
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    have hp := b.origin.block.prepared (s.live _) hs (s.length_le _) b.origin.frame
    refine add_le_add ((Nat.cast_le.mpr b.ends_size).trans ?_) hp.reserved_size
    rw [Nat.cast_add,Nat.cast_mul]
    push_cast
    have hh := exposed_width b h
    push_cast at hh
    gcongr
    linarith only [hh,h.positive]

include hs in
theorem middle_total :
    ∑ v, z.middleFee D₂ v ≤ (s.size:ℝ)^((1:ℝ)/10000) := by
  cases z with
  | exterior b _ => exact (b.block.prepared (s.live _) hs (s.length_le _) b.frame).charges
  | _ => simp [middleFee,onCore,core,Paths.extend]; positivity

include hs h in
theorem price_total : ∑ v, z.price D₂ v ≤ partCap s.size := by
  simp only [price,sum_add_distrib]
  rw [← Finset.sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact (add_le_add ((Nat.cast_le.mpr card_image_le).trans (z.plain_card hs h))
    (z.middle_total hs)).trans h.parts

end Constituent
end Selection

end LinearCycles.Pieces
end
