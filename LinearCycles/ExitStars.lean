module

public import LinearCycles.ExitTree

/-! Use the two parities of depth to group exits into stars. Each exit and both its star centers lie on one edge or coincide. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {D : Digraph E} {x y : E} {n : ℕ}
namespace ExitGraph
variable (g : ExitGraph src D)

def star (p : E → E) (k : ℕ) (x : E) := if g.depth x % 2 = k then x else p x

include g in
theorem stars :
    ∃ a b : E → E, (∀ x, ReachWithin D 1 x (a x)) ∧
      (∀ x, ReachWithin D 1 (a x) (b x)) ∧ (∀ x, ReachWithin D 1 (b x) x) ∧
      ∀ f, onClasses a f → onClasses b f → ∀ x y, src x = src y → f x = f y := by
  obtain ⟨p,hp⟩ := g.parent_exists
  have hu (x) : ReachWithin D 1 (p x) x := by
    rcases hp x with ⟨_,h⟩|⟨h,_⟩
    · rw [h]; exact .refl _ _
    exact .arc h
  have hv (x) : ReachWithin D 1 x (p x) := by
    rcases hp x with ⟨_,h⟩|⟨h,_⟩
    · rw [h]; exact .refl _ _
    exact .arc (g.undirected h)
  refine ⟨g.star p 0,g.star p 1,?_,?_,?_,?_⟩
  · intro x; unfold star; split
    · exact .refl _ _
    exact hv x
  · intro x; unfold star
    by_cases he : g.depth x % 2 = 0
    · rw [ite_eq_left he,ite_eq_right (by omega)]
      exact hv x
    rw [ite_eq_right he,ite_eq_left (by omega)]
    exact hu x
  · intro x; unfold star; split
    · exact .refl _ _
    exact hu x
  intro f ha hb x y h
  have he (n : ℕ) (z : E) (hn : g.depth z = n) : f z = f (root src z) := by
    induction n generalizing z with
    | zero =>
      rcases hp z with ⟨e,_⟩|⟨_,hh⟩
      · exact congrArg f e
      omega
    | succ n ih =>
      rcases hp z with ⟨e,_⟩|⟨hz,hd⟩
      · exact congrArg f e
      refine Eq.trans (b := f (p z)) ?_ ((ih (p z) (by omega)).trans
        (congrArg f (root_eq (g.common hz))))
      by_cases hd' : g.depth (p z) % 2 = 0
      · apply ha
        rw [star,star,ite_eq_left hd',ite_eq_right (by omega)]
      apply hb
      rw [star,star,ite_eq_left (show g.depth (p z) % 2 = 1 by omega),ite_eq_right (by omega)]
  exact (he _ x rfl).trans ((congrArg f (root_eq h)).trans (he _ y rfl).symm)

end ExitGraph

end LinearCycles.Tour
end
