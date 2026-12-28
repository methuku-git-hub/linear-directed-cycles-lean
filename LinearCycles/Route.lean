module

public import LinearCycles.TrafficCost

/-! Average translates of an arbitrary choice of short simple paths.
This needs no pre-existing invariant choice of paths. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

abbrev GroupOf (X : Digraph V) := ↥(automorphismGroup X)

variable {u v z : V} {t : ℕ}

def route (X : Digraph V) (t : ℕ) (u v : V) :=
  if h : ReachWithin X t u v then ((reachWithin_iff_simplePath.mp h).choose.vertices) else []

omit [Fintype V] in
theorem route_len (X : Digraph V) (t : ℕ) (u v : V) :
    (route X t u v).length ≤ t + 1 := by
  rw [route]
  split
  next h =>
    have he := (reachWithin_iff_simplePath.mp h).choose_spec
    exact Nat.sub_le_iff_le_add.mp he
  simp

omit [Fintype V] in
theorem route_piece (h : ReachWithin X t u v) :
    Piece X {z | z ∈ route X t u v} u v (route X t u v) := by
  rw [route,dite_eq_left h]
  let P := (reachWithin_iff_simplePath.mp h).choose
  exact ⟨P.nodup,P.head,P.last,P.chain,fun _ h => h⟩

omit [Fintype V] in
theorem piece_near {S : Set V} {l : List V} (h : Piece X S u v l)
    (hl : l.length ≤ t+1) (hz : z ∈ l) :
    ReachWithin (undirected X) t u z ∧ ReachWithin (undirected X) t v z := by
  have he {a b : V} {L : List V} (p : Piece X S a b L) (hp : L.length ≤ l.length) :
      ReachWithin (undirected X) t a b := by
    have hx : ReachWithin X t a b := reachWithin_iff_simplePath.mpr
      ⟨p.path,by change L.length - 1 ≤ t; omega⟩
    exact hx.map id (fun _ _ h => Or.inl h)
  constructor
  · have hx : l = l.dropLast ++ [v] := h.path.eq_dropLast_append
    rw [hx,List.mem_append,List.mem_singleton] at hz
    rcases hz with hz|rfl
    · obtain ⟨l',p,hp⟩ := h.shortenLeft hz
      exact he p hp.le
    exact he h le_rfl
  obtain ⟨l',p,hp⟩ := h.shortenRight hz
  exact reverse_underlying (he p hp)

def routeSet (X : Digraph V) (t : ℕ) (g : GroupOf X) (u v : V) : Set V :=
  {z | g • z ∈ route X t (g • u) (g • v)}

omit [Fintype V] in
theorem translated_route (h : ReachWithin X t u v) (g : GroupOf X) :
    ∃ l, Piece X (routeSet X t g u v) u v l ∧ l.length ≤ t+1 ∧
      ∀ z, z ∈ routeSet X t g u v → z ∈ l := by
  have hx := (reachWithin_invariant X (automorphismGroup_invariant X) g t u v).mpr h
  have hp := route_piece hx
  let L := route X t (g • u) (g • v)
  let f (a : V) := g⁻¹ • a
  refine ⟨L.map f,⟨hp.nodup.map (MulAction.injective _),?_,?_,?_,?_⟩,?_,?_⟩
  · simp only [L,List.head?_map,hp.head,Option.map_some,f,inv_smul_smul]
  · simp only [L,List.getLast?_map,hp.last,Option.map_some,f,inv_smul_smul]
  · rw [List.isChain_map]
    exact hp.chain.imp fun a b h => (automorphismGroup_invariant X g⁻¹ a b).mpr h
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    change g • (g⁻¹ • b) ∈ L
    rwa [smul_inv_smul]
  · rw [List.length_map]; exact route_len _ _ _ _
  intro z hz
  exact List.mem_map.mpr ⟨g • z,hz,inv_smul_smul _ _⟩

end LinearCycles.Tests
end
