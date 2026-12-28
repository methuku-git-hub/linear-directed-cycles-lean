module

public import DirectedCycles.CayleyWords
public import DirectedCycles.DigraphAutomorphismGroup

/-! Recognizing right Cayley digraphs via distinguishable outgoing arcs. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles

def TwoGenerator {V : Type} (X : Digraph V) : Prop :=
  ∃ (G : Type) (_inst : Group G) (_fin : Fintype G) (s t : G) (f : G ≃ V),
    s ≠ 1 ∧ t ≠ 1 ∧ s ≠ t ∧ Submonoid.closure ({s,t} : Set G) = ⊤ ∧
    ∀ g h : G, X (f g) (f h) ↔ CayleyDigraph ({s,t} : Set G) g h

theorem two_generator_of_arcs {V : Type} [Fintype V] {X : Digraph V}
    (e : V) (hl : Loopless X) (ht : VertexTransitive X) (hc : Connected X)
    (p q : V → V) (ha : ∀ a b, X a b ↔ b = p a ∨ b = q a)
    (hp : ∀ a, ¬ X (p a) a) (hq : ∀ a, X (q a) a) : TwoGenerator X := by
  classical
  let G := automorphismGroup X
  let : Fintype G := Fintype.ofFinite G
  have hsc := (vertexTransitive_connected_iff_stronglyConnected ht).mp hc
  have hm : ∀ (g : G) x, g.val (p x) = p (g.val x) ∧ g.val (q x) = q (g.val x) := by
    intro g x
    constructor
    · have he := (ha _ _).mp ((g.property x (p x)).mpr ((ha _ _).mpr (Or.inl rfl)))
      refine he.resolve_right ?_
      intro h
      apply hp x
      apply (g.property _ _).mp
      rw [h]
      exact hq _
    · have he := (ha _ _).mp ((g.property x (q x)).mpr ((ha _ _).mpr (Or.inr rfl)))
      refine he.resolve_left ?_
      intro h
      have h' := (g.property _ _).mpr (hq x)
      rw [h] at h'
      exact hp _ h'
  let F : G → V := fun g => g.val e
  have hi : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hf := hsc e x
    induction hf with
    | refl => exact hab
    | @tail u v _ huv ih =>
      rcases (ha u v).mp huv with rfl | rfl
      · rw [(hm a u).1,(hm b u).1,ih]
      · rw [(hm a u).2,(hm b u).2,ih]
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨g,hg⟩ := ht e x
    exact ⟨⟨g.toEquiv,g.map_arc⟩,hg⟩
  let f := Equiv.ofBijective F ⟨hi,hs⟩
  obtain ⟨s,hs⟩ := hs (p e)
  obtain ⟨t,ht'⟩ := f.surjective (q e)
  have h1 : f 1 = e := rfl
  change f s = p e at hs
  have mul : ∀ g h : G, f (g*h) = g.val (f h) := fun _ _ => rfl
  have eq : ∀ g h : G, X (f g) (f h) ↔ CayleyDigraph ({s,t} : Set G) g h := by
    intro g h
    have hgs : f (g*s) = p (f g) := by rw [mul,hs]; exact (hm g e).1
    have hgt : f (g*t) = q (f g) := by rw [mul,ht']; exact (hm g e).2
    rw [ha,← hgs,← hgt,f.injective.eq_iff,f.injective.eq_iff]
    simp [CayleyDigraph]
  refine ⟨G,inferInstance,inferInstance,s,t,f,?_,?_,?_,?_,eq⟩
  · intro he
    rw [he,h1] at hs
    exact hl e ((ha e e).mpr (Or.inl hs))
  · intro he
    rw [he,h1] at ht'
    exact hl e ((ha e e).mpr (Or.inr ht'))
  · intro he
    rw [he,ht'] at hs
    exact hp e (hs ▸ hq e)
  · let S := ({s,t} : Set G)
    have hx : ∀ x, f.symm x ∈ Submonoid.closure S := by
      intro x
      have hh := hsc e x
      induction hh with
      | refl => rw [← h1,f.symm_apply_apply]; exact one_mem _
      | @tail u v _ huv ih =>
        obtain ⟨a,ha,he⟩ := (eq (f.symm u) (f.symm v)).mp (by simpa using huv)
        rw [he]
        exact mul_mem ih (Submonoid.subset_closure ha)
    exact top_unique (fun g _ => by simpa using hx (f g))

end LinearCycles
