module

public import LinearCycles.WalkPosition
public import LinearCycles.SubwordSupport

/-! Slots indexed by piece and position within the piece. Both endpoints of a subword are read in the frame at the start of the subword. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Intervals.Model
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n : ℕ} {x y : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b C H L R : ℕ}

def slotVisit (ht : VertexTransitive X) (e : V) (p : Plan) (i k : ℕ) (x : List (Letters X p)) :=
  finalAt ht e p.radius k (x.take (i+1))

omit [Fintype V] in
theorem visit_last (ht : VertexTransitive X) (e : V) (hi : i ≤ j) (hj : j < x.length) (k : ℕ) :
    slotVisit ht e p j k x = frame ht e (x.take i) • finalAt ht e p.radius k (part x i (j+1)) := by
  rw [slotVisit,← cut_prefix x (show i ≤ j+1 by omega),final_append]
  rw [part_length _ _ hj]
  omega

omit [Fintype V] in
theorem visit_letter (ht : VertexTransitive X) (e : V) (hi : i < x.length) (k : ℕ) :
    slotVisit ht e p i k x = frame ht e (x.take i) • slot e p.radius x[i] k := by
  rw [slotVisit,List.take_succ_eq_append_getElem hi,final_append _ _ _ _ _ (by simp)]
  rfl

omit [Fintype V] in
theorem visit_first (ht : VertexTransitive X) (e : V) (hi : i ≤ j) (hj : j < x.length) (k : ℕ) :
    slotVisit ht e p i k x = frame ht e (x.take i) • initial e p.radius k (part x i (j+1)) := by
  have hp := hi.trans_lt hj
  rw [visit_letter _ _ hp,part,List.drop_take,List.drop_eq_getElem_cons hp]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j+1-i ≠ 0)
  rw [ha,List.take_succ_cons,initial]

omit [Fintype V] in
theorem visit_subword (ht : VertexTransitive X) (e : V) (hi : i ≤ j) (hj : j < l)
    (hl : l ≤ x.length) (k : ℕ) :
    slotVisit ht e p j k x = frame ht e (x.take i) • slotVisit ht e p (j-i) k (part x i l) := by
  rw [visit_last _ _ hi (hj.trans_le hl),slotVisit,part,part,List.take_drop,List.take_take,
    min_eq_left (by omega),show i+(j-i+1) = j+1 by omega]

theorem active_early (D : Model (Letters X p) V) (hx : D.pre D.test x ≠ 0)
    (hi : i < j) (hj : j ≤ x.length) : D.early (part x i j) ≠ 0 := by
  by_cases hh : j-i < x.length
  · have hw := D.proper_weight hx hi.le hj hh
    rw [weight_factor _ (by rw [part_length _ _ hj]; omega),D.test_eq] at hw
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have he : i = 0 := by omega
  have he' : j = x.length := by omega
  rw [he,he',part,List.take_length,List.drop_zero]
  exact right_ne_zero_of_mul hx

end LinearCycles.Pieces
end
