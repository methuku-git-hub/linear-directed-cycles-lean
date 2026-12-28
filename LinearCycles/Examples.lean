module

public import LinearCycles.EvenCase
public import LinearCycles.OddCase
public import LinearCycles.PathVisits
public import LinearCycles.Perimeter

/-! Both constructions of Theorem 1.1 and the longest-path consequence.
Cycle length counts arcs. The path estimate counts vertices. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles

theorem break_cycle {V : Type} {X : Digraph V} (C : Cycle X) :
    ∃ (x y : V) (P : SimplePath X x y), P.vertices.length = C.length := by
  let l := List.ofFn C.vertex
  have hlen : l.length = C.length := List.length_ofFn
  have hc : l.IsChain X := (circularChain_ofFn _ C.arc).1
  have hd : l.Nodup := List.nodup_ofFn.mpr C.vertex.injective
  have hn : l ≠ [] := List.length_pos_iff.mp (by have := C.two_le;omega)
  exact ⟨l.head hn,l.getLast hn,⟨l,hd,List.head?_eq_some_head hn,List.getLast?_eq_some_getLast hn,hc⟩,hlen⟩

def Longest {V : Type} {X : Digraph V} (C : Cycle X) : Prop :=
  ∀ D : Cycle X, D.length ≤ C.length

def LongestPath {V : Type} {X : Digraph V} {x y : V} (P : SimplePath X x y) : Prop :=
  ∀ (a b : V) (Q : SimplePath X a b), Q.vertices.length ≤ P.vertices.length

theorem exists_longest_path {V : Type} [Fintype V] {X : Digraph V} (C : Cycle X) :
    ∃ (x y : V) (P : SimplePath X x y), LongestPath P := by
  classical
  let s := (Finset.range (Fintype.card V+1)).filter fun k =>
    ∃ (x y : V) (P : SimplePath X x y), P.vertices.length = k
  have hmem : ∀ (x y : V) (P : SimplePath X x y), P.vertices.length ∈ s :=
    fun x y P => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le P.nodup.length_le_card),x,y,P,rfl⟩
  obtain ⟨x,y,P,_⟩ := break_cycle C
  have hs : s.Nonempty := ⟨_,hmem x y P⟩
  obtain ⟨a,b,Q,hQ⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
  exact ⟨a,b,Q,fun i j q => (s.le_max' _ (hmem i j q)).trans_eq hQ.symm⟩

open Honeycomb

theorem longest_honeycomb {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∃ C : Cycle (graph m), Longest C ∧
      (Even m → C.length = 5*m^2) ∧ (Odd m → C.length = 5*m^2+3) := by
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨⟨C,hc⟩,hb⟩ := even_exact hm he
    exact ⟨C,fun D => (hb D).trans_eq hc.symm,fun _ => hc,
      fun ho => (Nat.not_even_iff_odd.mpr ho he).elim⟩
  have hm' : 3 ≤ m := by obtain ⟨k,hk⟩ := ho;omega
  obtain ⟨⟨C,hc⟩,hb⟩ := odd_exact hm' ho
  exact ⟨C,fun D => (hb D).trans_eq hc.symm,
    fun he => (Nat.not_even_iff_odd.mpr ho he).elim,fun _ => hc⟩

/-- Theorem 1.1(ii), including the path estimate on the same examples. -/
theorem perimeter_cayley (m : ℕ) (hm : 2 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (X : Digraph V), Fintype.card V = 6*m^2 ∧
      Loopless X ∧ Connected X ∧ VertexTransitive X ∧ TwoGenerator X ∧
      (∃ C : Cycle X, Longest C ∧
        (Even m → Fintype.card V - C.length = Fintype.card V / 6) ∧
        (Odd m → Fintype.card V - C.length = Fintype.card V / 6 - 3)) ∧
      ∀ (a b : V) (P : SimplePath X a b), P.vertices.length ≤ 5*m^2+20*m := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨C,hc,he,ho⟩ := longest_honeycomb hm
  refine ⟨Vertex m,inferInstance,graph m,size,loopless,connected,transitive,cayley,
    ⟨C,hc,?_,?_⟩,fun _ _ => path_vertices hm⟩
  · intro h
    rw [size,he h]
    omega
  · intro h
    rw [size,ho h]
    omega

theorem path_deficit {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∃ (x y : Vertex m) (P : SimplePath (graph m) x y), LongestPath P ∧
      m^2-20*m ≤ Fintype.card (Vertex m)-P.vertices.length ∧
      Fintype.card (Vertex m)-P.vertices.length ≤ m^2 := by
  obtain ⟨C,hc⟩ := five_cycle hm
  obtain ⟨x,y,P,hp⟩ := exists_longest_path C
  obtain ⟨a,b,Q,hq⟩ := break_cycle C
  have hh := hp a b Q
  have hb := path_vertices hm P
  refine ⟨x,y,P,hp,?_⟩
  rw [size]
  omega

theorem path_misses_unbounded (B : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (X : Digraph V), Loopless X ∧ Connected X ∧
      VertexTransitive X ∧ TwoGenerator X ∧ B ≤ Fintype.card V ∧
      (∃ C : Cycle X, Longest C ∧ 6*(Fintype.card V - C.length) = Fintype.card V) ∧
      ∀ (a b : V) (P : SimplePath X a b), B ≤ Fintype.card V - P.vertices.length := by
  let m := 2*(B+20)
  have hm : 2 ≤ m := by unfold m; omega
  have he : Even m := ⟨B+20,by unfold m;omega⟩
  obtain ⟨V,inst,X,hn,hl,hc,ht,hg,⟨C,hC,hg',_⟩,hp⟩ := perimeter_cayley m hm
  have hb : B+20*m ≤ m^2 := by unfold m; nlinarith
  refine ⟨V,inst,X,hl,hc,ht,hg,by omega,⟨C,hC,by rw [hg' he,hn];omega⟩,?_⟩
  intro a b P
  have := hp a b P
  omega

end LinearCycles
