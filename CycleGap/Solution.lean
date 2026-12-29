module

public import LinearCycles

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
  obtain ⟨δ,hδ,h⟩ := LinearCycles.directed_linear
  refine ⟨δ,hδ,?_⟩
  intro V _ X hn hl hc ht
  have hX : DirectedCycles.VertexTransitive X := by
    intro x y
    obtain ⟨g,he,hg⟩ := ht x y
    exact ⟨⟨g,hg⟩,he⟩
  rw [← Nat.card_eq_fintype_card] at hn ⊢
  obtain ⟨C,hC⟩ := h V X hn hl hc hX
  exact ⟨C.length,C.two_le,hC,C.vertex,C.arc⟩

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
  constructor
  · intro m hm
    obtain ⟨V,inst,X,hn,hl,hc,ht,⟨C,hC⟩⟩ := LinearCycles.perimeter_layered m hm
    refine ⟨V,inst,X,hn,hl,hc,?_,C.length,C.two_le,⟨C.vertex,C.arc⟩,?_,?_⟩
    · intro x y
      obtain ⟨g,hg⟩ := ht x y
      exact ⟨g.toEquiv,hg,g.map_arc⟩
    · intro k hk v hv
      exact (hC ⟨k,hk,v,hv⟩).1
    · simpa only [hn] using (hC C).2
  · intro m hm
    obtain ⟨V,inst,X,hn,hl,hc,ht,⟨G,grp,fin,s,t,f,hs,ht',hst,hgen,hf⟩,
      ⟨C,hC,he,ho⟩,hp⟩ := LinearCycles.perimeter_cayley m hm
    refine ⟨V,inst,X,hn,hl,hc,?_,⟨G,grp,fin,s,t,f,hs,ht',hst,hgen,?_⟩,
      ⟨C.length,C.two_le,⟨C.vertex,C.arc⟩,?_,?_,?_⟩,?_⟩
    · intro x y
      obtain ⟨g,hg⟩ := ht x y
      exact ⟨g.toEquiv,hg,g.map_arc⟩
    · intro g h
      rw [hf]
      simp [DirectedCycles.CayleyDigraph]
    · intro k hk v hv
      exact hC ⟨k,hk,v,hv⟩
    · intro h
      have := he h
      omega
    · intro h
      have := ho h
      omega
    · intro l hnd hch
      by_cases h : l = []
      · simp [h]
      exact hp (l.head h) (l.getLast h)
        ⟨l,hnd,List.head?_eq_some_head h,List.getLast?_eq_some_getLast h,hch⟩

end CycleGap
