module

public import LinearCycles.NetworkGuards
public import LinearCycles.OrbitLoad

/-! Each constituent is viewed in its translating frame. A pointwise bound on the sum of its charges bounds the expected charge at one site across all starting vertices. -/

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
variable {s}
def partCap (N : ℕ) := (N:ℝ)^((11:ℝ)/1000)

def Constituent.frame : s.Constituent → Aut X
  | .short _ _ z => z.2.1
  | .exterior b _ => b.frame
  | .tail z => z.1

def Constituent.base : s.Constituent → s.Constituent
  | .short i h z => .short i h ⟨z.1,1,z.2.2⟩
  | .exterior b j => .exterior { b with frame := 1 } j
  | .tail z => .tail (1,z.2)

structure TurnPrices (s : Selection ht e α ε C B u) where
  fee : s.Constituent → V → ℝ
  fixed : s.Constituent → Finset V
  nn : ∀ z v, 0 ≤ fee z v
  covers : ∀ z v, v ∈ fixed z → 1 ≤ fee z v
  total : ∀ z, ∑ v, fee z v ≤ partCap s.size
  invariant : ∀ z v, fee z v = fee z.base (z.frame⁻¹ • v)

namespace TurnPrices
variable (c : s.TurnPrices) (v : V)

theorem tail_mean : s.drawTail.bill (fun z => c.fee z v) ≤ partCap s.size := by
  unfold drawTail tailPaths
  rw [Itinerary.single_bill]
  exact Paths.orbit_site_bill (f := fun z => c.fee (.tail z)) ht v _ _ _
    (by unfold partCap; positivity) (fun z => c.total (.tail (1,z)))
    (fun g z => c.invariant (.tail (g,z)) v)

theorem short_mean (i : s.Length) (h : ¬s.long (len i.val)) :
    (s.shortStep i h).bill (fun z => c.fee z v) ≤ partCap s.size := by
  refine (Itinerary.single_bill (wholePaths ht e s.p s.w (len i.val) (cutWindow B (len i.val)))
    (Constituent.short i h) (fun z => c.fee z v)).trans_le ?_
  refine Paths.mix_bound (wholeCut ht e s.p s.w (len i.val) (cutWindow B (len i.val)))
    (flat _).nonneg (flat _).norm (fun a z => c.fee (.short i h ⟨a,z⟩) v) (fun a => ?_)
  unfold wholeCut Paths.allRecords
  exact Paths.orbit_site_bill (f := fun z => c.fee (.short i h ⟨a,z⟩)) ht v _ _ _
    (by unfold partCap; positivity) (fun z => c.total (.short i h ⟨a,1,z⟩))
    (fun g z => c.invariant (.short i h ⟨a,g,z⟩) v)

theorem long_mean (i : s.Length) (h : s.long (len i.val)) :
    (s.longStep i h).bill (fun z => c.fee z v) ≤ partCap s.size := by
  refine (Itinerary.single_bill ((s.family i).paths (s.fit i))
    (fun z => Constituent.exterior ⟨i,h,z.2.1,z.2.2⟩ z.1) (fun z => c.fee z v)).trans_le ?_
  refine Paths.mix_bound ((s.family i).fixedCut (s.fit i)) (flat _).nonneg (flat _).norm
    (fun a z => c.fee (.exterior ⟨i,h,z.1,z.2⟩ a) v) (fun a => ?_)
  unfold CoreFamily.fixedCut
  exact Paths.orbit_site_bill (f := fun z => c.fee (.exterior ⟨i,h,z.1,z.2⟩ a)) ht v _ _ _
    (by unfold partCap; positivity) (fun z => c.total (.exterior ⟨i,h,1,z⟩ a))
    (fun g z => c.invariant (.exterior ⟨i,h,g,z⟩ a) v)

theorem cut_mean (i : s.Length) :
    (s.drawCut i).bill (fun z => c.fee z v) ≤ partCap s.size := by
  unfold drawCut
  split
  next h => exact c.long_mean v i h
  next h => exact c.short_mean v i h

end TurnPrices
end Selection

end LinearCycles.Pieces
end
