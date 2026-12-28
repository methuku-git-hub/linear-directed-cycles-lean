module

public import LinearCycles.Degree

/-! Passing to symmetric arcs in a simple graph. A simple undirected cycle
is a cyclically adjacent list of distinct vertices with at least three entries. -/

@[expose] public section
namespace LinearCycles
open DirectedCycles

/-- The uniform linear lower bound in Theorem 1.2, with its constant fixed.
The general assertion that such a constant exists is still open in this development. -/
def LinearBound (δ : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V), 2 ≤ Nat.card V →
    Loopless D → Connected D → VertexTransitive D →
    ∃ C : Cycle D, δ * (Nat.card V : ℝ) ≤ C.length

def DirectedLinear : Prop := ∃ δ : ℝ, 0 < δ ∧ LinearBound δ

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def TransitiveGraph := ∀ x y : V, ∃ g : G ≃g G, g x = y

omit [Fintype V] in
theorem symmetric_transitive (ht : TransitiveGraph G) : VertexTransitive G.Adj := by
  intro x y
  obtain ⟨g,hg⟩ := ht x y
  exact ⟨⟨g.toEquiv,fun _ _ => g.map_adj_iff⟩,hg⟩

omit [Fintype V] in
theorem symmetric_connected (hc : G.Connected) : Connected G.Adj :=
  stronglyConnected_connected fun x y =>
    (SimpleGraph.reachable_iff_reflTransGen x y).mp (hc.preconnected x y)

theorem symmetric_min_degree (hn : 3 ≤ Nat.card V) (hc : G.Connected)
    (ht : TransitiveGraph G) (v : V) : 2 ≤ {x | G.Adj x v}.ncard := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  by_contra! he
  have uniq (x a b : V) (ha : G.Adj a x) (hb : G.Adj b x) : a = b := by
    obtain ⟨g,hg⟩ := ht x v
    have hy : {y | G.Adj y v}.ncard ≤ 1 := by omega
    apply g.injective
    refine (Set.ncard_le_one (Set.toFinite _)).mp hy (g a) ?_ (g b) ?_
    · change G.Adj (g a) v; rw [← hg]; exact g.map_adj_iff.mpr ha
    change G.Adj (g b) v; rw [← hg]; exact g.map_adj_iff.mpr hb
  have hr (b : V) := (SimpleGraph.reachable_iff_reflTransGen v b).mp (hc.preconnected v b)
  obtain ⟨w,hw⟩ := exists_ne v
  obtain ⟨u,hu,_⟩ := (hr w).cases_head.resolve_left (Ne.symm hw)
  have hh : Set.univ ⊆ ({v,u} : Set V) := by
    intro b hb
    clear hb
    have h := hr b
    induction h with
    | refl => simp
    | @tail a b _ hab ih =>
      rcases ih with (rfl | he)
      · exact Or.inr (uniq _ _ _ hab.symm hu.symm)
      change a = u at he
      subst a
      exact Or.inl (uniq _ _ _ hab.symm hu)
  have hle := Set.ncard_le_ncard hh
  rw [Set.ncard_univ,Set.ncard_pair hu.ne] at hle
  omega

/-- Every directed length in the bidirected graph is matched or exceeded
by the length of a simple undirected cycle. This also handles a digon. -/
theorem symmetric_circumference (hn : 3 ≤ Nat.card V) (hc : G.Connected)
    (ht : TransitiveGraph G) (C : Cycle G.Adj) :
    ∃ C' : Cycle G.Adj, 3 ≤ C'.length ∧ C.length ≤ C'.length := by
  by_cases h : 3 ≤ C.length
  · exact ⟨C,h,le_rfl⟩
  have : Nonempty V := ⟨C.vertex ⟨0,by have := C.two_le; omega⟩⟩
  obtain ⟨C',h'⟩ := degree_cycle (D := G.Adj) (fun _ h => h.ne rfl) (by decide : 0 < 2)
    (symmetric_min_degree G hn hc ht)
  exact ⟨C',h',by omega⟩

theorem undirected_consequence {δ : ℝ} (h : LinearBound δ)
    (hn : 3 ≤ Nat.card V) (hc : G.Connected) (ht : TransitiveGraph G) :
    ∃ C : Cycle G.Adj, 3 ≤ C.length ∧ δ * (Nat.card V : ℝ) ≤ C.length ∧
      C.length ≤ Nat.card V := by
  obtain ⟨C,hC⟩ := h V G.Adj (by omega) (fun _ he => he.ne rfl)
    (symmetric_connected G hc) (symmetric_transitive G ht)
  obtain ⟨C',h₁,h₂⟩ := symmetric_circumference G hn hc ht C
  exact ⟨C',h₁,hC.trans (by exact_mod_cast h₂),by simpa [Nat.card_eq_fintype_card] using
    C'.length_le_card⟩

end LinearCycles
