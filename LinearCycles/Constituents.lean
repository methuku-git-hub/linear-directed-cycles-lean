module

public import LinearCycles.LengthChoice
public import LinearCycles.PathBridge

/-! For each retained length choose the disjoint exterior classes before drawing any records. A core stores its class and frame. The final cut is fixed outside the core. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)

abbrev cutWord (i : s.Length) := CutWord X s.p (len i.val) (cutWindow B (len i.val))
abbrev lastCut (i : s.Length) := Fin ((cutWindow B (len i.val)).right+1)

def classes (i : s.Length) : Finset ((ℕ × ℕ) × Finset (s.cutWord i)) :=
  ((s.live i).short_exteriors s.exponent (s.dimensions (s.live i))).choose

theorem family (i : s.Length) :
    CoreFamily ht e s.p (len i.val) (cutWindow B (len i.val)) s.w C
      (firstLength B (len i.val)) (s.classes i) :=
  ((s.live i).short_exteriors s.exponent (s.dimensions (s.live i))).choose_spec.1

theorem fit (i : s.Length) (z : s.classes i) :
    FitsCore (len i.val) (cutWindow B (len i.val)) z.val.1 :=
  ((s.live i).short_exteriors s.exponent (s.dimensions (s.live i))).choose_spec.2 _ z.property

structure Core (s : Selection ht e α ε C B u) where
  idx : s.Length
  long : s.long (len idx.val)
  frame : Aut X
  key : s.classes idx

abbrev tailSize := tailLength B s.size

inductive Constituent (s : Selection ht e α ε C B u)
  | short (i : s.Length) (h : ¬s.long (len i.val))
      (z : WholeRecord X s.p (len i.val) (cutWindow B (len i.val)))
  | exterior (b : s.Core) (j : s.lastCut b.idx)
  | tail (z : Aut X × Word X s.p s.tailSize)

variable {s}

def Constituent.core : s.Constituent → Option s.Core
  | .short _ _ _ => none
  | .exterior b _ => some b
  | .tail _ => none

def onCore (f : s.Core → ℝ) (z : s.Constituent) := Paths.extend f z.core

theorem onCore_nn {f : s.Core → ℝ} (hf : ∀ z, 0 ≤ f z) (z : s.Constituent) :
    0 ≤ onCore f z := by
  cases z with
  | exterior b => exact hf b
  | short => exact le_rfl
  | tail => exact le_rfl

namespace Core
variable (b : s.Core)
abbrev R := len b.idx.val
abbrev left := b.key.val.1.1
abbrev right := b.key.val.1.2
abbrev words := s.cutWord b.idx

theorem block : CoreClass ht e s.p b.R (cutWindow B b.R) s.w C
    (firstLength B b.R) (b.left,b.right) b.key.val.2 :=
  (s.family b.idx).block b.key

def sites := b.block.sites s.size b.frame

theorem bounds : FitsCore b.R (cutWindow B b.R) (b.left,b.right) :=
  s.fit _ b.key

theorem supported {o : b.words} (h : (b.sites.law.mass o) ≠ 0) :
    o ∈ b.key.val.2 ∧ o ∈ cutSupport ht e s.p b.R (cutWindow B b.R) s.w := by
  have hm : o ∈ b.key.val.2 := by
    by_contra hn
    exact h (ite_eq_right hn)
  exact ⟨hm,((s.family b.idx).data _ b.key.property).1 hm⟩

end Core
end Selection

end LinearCycles.Pieces
end
