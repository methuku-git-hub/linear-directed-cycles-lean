module

public import LinearCycles.Constituents

/-! Combine the cut walks and tail in the selected kernel. Each turn has at most eighteen constituents. The total loss is at most eight times the order times the common omitted probability. -/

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

abbrev step (i : s.Length) := mixture ht e s.p u B s.w i.val

def longStep (i : s.Length) (h : s.long (len i.val)) : Itinerary X (s.step i) s.Constituent :=
  Itinerary.single ((s.family i).paths (s.fit i))
    (fun z => .exterior ⟨i,h,z.2.1,z.2.2⟩ z.1)

def shortStep (i : s.Length) (h : ¬s.long (len i.val)) : Itinerary X (s.step i) s.Constituent :=
  Itinerary.single (wholePaths ht e s.p s.w (len i.val) (cutWindow B (len i.val)))
    (Constituent.short i h)

def drawCut (i : s.Length) : Itinerary X (s.step i) s.Constituent :=
  if h : s.long (len i.val) then s.longStep i h else s.shortStep i h

theorem tail_pos : 0 < (model ht e s.p s.w).sigma s.tailSize :=
  (s.longest.advance.1 _ (s.dimensions s.longest).tail).1

def drawTail : Itinerary X (tailKernel ht e s.p s.w s.tailSize) s.Constituent :=
  Itinerary.single (tailPaths ht e s.p s.w s.tail_pos) Constituent.tail

def walk : Itinerary X s.kernel s.Constituent :=
  Itinerary.product s.chosen s.drawCut s.drawTail

def turn : Itinerary X (two (Q s.kernel)) s.Constituent := s.walk.passage

theorem cut_width (i : s.Length) : (s.drawCut i).width 1 := by
  unfold drawCut
  split <;> exact fun _ => le_rfl

theorem turn_width : s.turn.width 18 :=
  Itinerary.turn_width s.chosen s.drawCut s.drawTail s.cut_width (fun _ => le_rfl)

def lossLimit := (Fintype.card V:ℝ) * (1/(s.size:ℝ)^((1:ℝ)/100))

theorem cut_loss (i : s.Length) : (s.drawCut i).loss ≤ s.lossLimit := by
  unfold drawCut
  split
  next h =>
    exact ((s.family i).paths_loss (s.fit i)).trans
      (mul_le_mul_of_nonneg_left (s.omitted_small h) (Nat.cast_nonneg _))
  next h =>
    exact (whole_loss ht e s.p s.w (len i.val) (cutWindow B (len i.val))).trans_le
      (by unfold lossLimit; positivity)

theorem turn_loss : s.turn.loss ≤ 8*s.lossLimit :=
  Itinerary.turn_loss s.chosen s.drawCut s.drawTail s.cut_loss
    (tail_loss ht e s.p s.w s.tail_pos)

def average (f : s.Core → ℝ) (i : s.Length) (h : s.long (len i.val)) :=
  Fintype.card V * exteriorMean ht e s.w (s.classes i)
    (fun g z => f ⟨i,h,g,z⟩)

theorem cut_bill {f : s.Core → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ i h, s.average f i h ≤ b) (i : s.Length) :
    (s.drawCut i).bill (onCore f) ≤ b := by
  unfold drawCut
  split
  next h =>
    refine (Itinerary.single_bill ((s.family i).paths (s.fit i))
      (fun z => Constituent.exterior ⟨i,h,z.2.1,z.2.2⟩ z.1) (onCore f)).trans_le ?_
    exact ((s.family i).paths_bill (s.fit i) (fun g z => f ⟨i,h,g,z⟩)).trans_le (hi i h)
  next h =>
    refine (Itinerary.single_bill (wholePaths ht e s.p s.w (len i.val) (cutWindow B (len i.val)))
      (Constituent.short i h) (onCore f)).trans_le ?_
    exact (Paths.bill_zero _).trans_le hb

theorem turn_bill {f : s.Core → ℝ} {b : ℝ} (hf : ∀ z, 0 ≤ f z) (hb : 0 ≤ b)
    (hi : ∀ i h, s.average f i h ≤ b) : s.turn.bill (onCore f) ≤ 8*b := by
  refine Itinerary.turn_bill s.chosen s.drawCut s.drawTail (onCore_nn hf) (s.cut_bill hb hi) ?_
  refine (Itinerary.single_bill (tailPaths ht e s.p s.w s.tail_pos)
    Constituent.tail (onCore f)).trans ?_
  exact Paths.bill_zero _

end Selection

end LinearCycles.Pieces
end
