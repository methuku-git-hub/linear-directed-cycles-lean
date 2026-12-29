module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A linear bound for directed cycles in vertex-transitive digraphs

Theorems 1.2 and 1.1 of Bowen Li and Abhishek Methuku.
The first result gives a uniform lower bound. The two families in the
second show that even a longest cycle can miss a positive fraction.

A digraph is a relation X. Connectivity ignores orientation. A cycle is
an injective enumeration with cyclic adjacency, allowing length two.
Paths are lists of distinct vertices, with each consecutive pair an arc.
For the second family f identifies the digraph with the right Cayley
digraph of a finite group, generated as a monoid by two distinct elements.
-/

public section
namespace CycleGap

/-- Theorem 1.2. A single positive real fraction works at every order.
The graph is loopless. Connectivity uses the underlying undirected relation.
Every ordered pair of vertices is related by an automorphism of the digraph.
The embedding enumerates distinct vertices, and rotation supplies every arc
of the cycle, including the closing arc. -/
theorem linear :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : V → V → Prop),
      2 ≤ Fintype.card V →
      (∀ x, ¬ X x x) →
      (∀ x y, Relation.ReflTransGen (fun u v => X u v ∨ X v u) x y) →
      (∀ x y, ∃ g : Equiv.Perm V, g x = y ∧ ∀ u v, X (g u) (g v) ↔ X u v) →
      ∃ k : ℕ, 2 ≤ k ∧ δ * (Fintype.card V : ℝ) ≤ k ∧
        ∃ v : Fin k ↪ V, ∀ i, X (v i) (v (finRotate k i)) := by
  sorry

/-- Both families, with the circumference c witnessed by an actual cycle.
The universal bound on k certifies that c is the maximum. In the second
family the path bound counts vertices, including the two endpoints. -/
theorem perimeter :
    (∀ m : ℕ, 1 ≤ m →
      ∃ (V : Type) (_ : Fintype V) (X : V → V → Prop),
        Fintype.card V = 12*m ∧
        (∀ x, ¬ X x x) ∧
        (∀ x y, Relation.ReflTransGen (fun u v => X u v ∨ X v u) x y) ∧
        (∀ x y, ∃ g : Equiv.Perm V, g x = y ∧ ∀ u v, X (g u) (g v) ↔ X u v) ∧
        ∃ c : ℕ, 2 ≤ c ∧
          (∃ v : Fin c ↪ V, ∀ i, X (v i) (v (finRotate c i))) ∧
          (∀ k : ℕ, 2 ≤ k → ∀ v : Fin k ↪ V, (∀ i, X (v i) (v (finRotate k i))) → k ≤ c) ∧
          12*m - c ≥ m) ∧
    (∀ m : ℕ, 2 ≤ m →
      ∃ (V : Type) (_ : Fintype V) (X : V → V → Prop),
        Fintype.card V = 6*m^2 ∧
        (∀ x, ¬ X x x) ∧
        (∀ x y, Relation.ReflTransGen (fun u v => X u v ∨ X v u) x y) ∧
        (∀ x y, ∃ g : Equiv.Perm V, g x = y ∧ ∀ u v, X (g u) (g v) ↔ X u v) ∧
        (∃ (G : Type) (_ : Group G) (_ : Fintype G) (s t : G) (f : G ≃ V),
          s ≠ 1 ∧ t ≠ 1 ∧ s ≠ t ∧ Submonoid.closure ({s,t} : Set G) = ⊤ ∧
          ∀ g h, X (f g) (f h) ↔ h = g*s ∨ h = g*t) ∧
        (∃ c : ℕ, 2 ≤ c ∧
          (∃ v : Fin c ↪ V, ∀ i, X (v i) (v (finRotate c i))) ∧
          (∀ k : ℕ, 2 ≤ k → ∀ v : Fin k ↪ V, (∀ i, X (v i) (v (finRotate k i))) → k ≤ c) ∧
          (Even m → 6*m^2 - c = m^2) ∧
          (Odd m → 6*m^2 - c = m^2 - 3)) ∧
        ∀ l : List V, l.Nodup → l.IsChain X → l.length ≤ 5*m^2+20*m) := by
  sorry

end CycleGap
