module

public import LinearCycles.ClassPass

/-! Choose a root in each exit fiber. Every nonroot can be assigned an adjacent parent at exactly one smaller depth. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {D : Digraph E} {x y : E} {n : ℕ}

structure ExitGraph (src : E → V) (D : Digraph E) : Prop where
  common : ∀ ⦃x y⦄, D x y → src x = src y
  undirected : ∀ ⦃x y⦄, D x y → D y x
  connected : ∀ ⦃x y⦄, src x = src y → ∃ n, ReachWithin D n x y

namespace ExitGraph
variable (g : ExitGraph src D)

omit [Fintype E] in
theorem source (g : ExitGraph src D) (h : ReachWithin D n x y) : src x = src y := by
  obtain ⟨p,hp⟩ := h
  clear hp
  induction p with
  | nil => rfl
  | cons _ h ih => exact ih.trans (g.common h)

def root (src : E → V) (x : E) : E := (rank_below src x 0 (Nat.zero_le _)).choose

theorem root_source (src : E → V) (x : E) : src (root src x) = src x :=
  (rank_below src x 0 (Nat.zero_le _)).choose_spec.1

theorem root_eq (h : src x = src y) : root src x = root src y :=
  rank_injective src ((root_source src x).trans (h.trans (root_source src y).symm))
    ((rank_below src x 0 (Nat.zero_le _)).choose_spec.2.trans
      (rank_below src y 0 (Nat.zero_le _)).choose_spec.2.symm)

def depth (x : E) := Nat.find (g.connected (root_source src x))

theorem depth_le (h : ReachWithin D n (root src x) x) : g.depth x ≤ n :=
  Nat.find_min' (g.connected (root_source src x)) h

theorem depth_root (x : E) : g.depth (root src x) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply g.depth_le
  rw [root_eq (root_source src x)]
  exact .refl _ _

theorem step (x : E) : x = root src x ∨ ∃ y, D y x ∧ g.depth x = g.depth y + 1 := by
  have hx : ReachWithin D (g.depth x) (root src x) x :=
    Nat.find_spec (g.connected (root_source src x))
  let a := root src x
  have he : a = root src x := rfl
  change ReachWithin D (g.depth x) a x at hx
  generalize a = z at hx he
  obtain ⟨p,hp⟩ := hx
  cases p with
  | nil => exact .inl he
  | @cons y _ w h =>
    right
    refine ⟨y,h,?_⟩
    rw [Walk.length] at hp
    have hy : ReachWithin D w.length (root src y) y := by
      rw [root_eq (g.common h),← he]
      exact ⟨w,le_rfl⟩
    have hu := g.depth_le hy
    have hv : ReachWithin D (g.depth y) (root src y) y :=
      Nat.find_spec (g.connected (root_source src y))
    rw [root_eq (g.common h)] at hv
    have := g.depth_le (hv.trans (.arc h))
    omega

theorem parent_exists :
    ∃ p : E → E, ∀ x, (x = root src x ∧ p x = x) ∨
      (D (p x) x ∧ g.depth x = g.depth (p x) + 1) := by
  refine Classical.axiomOfChoice (β := fun _ : E => E)
    (r := fun x y => (x = root src x ∧ y = x) ∨ (D y x ∧ g.depth x = g.depth y + 1)) ?_
  intro x
  rcases g.step x with h|⟨y,hy⟩
  · exact ⟨x,.inl ⟨h,rfl⟩⟩
  exact ⟨y,.inr hy⟩

end ExitGraph

end LinearCycles.Tour
end
