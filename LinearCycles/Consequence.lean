module

public import LinearCycles.SmallGrowth
public import LinearCycles.Component

/-! Unconditional path and undirected conclusions at a fixed small-growth scale. -/

public section
open DirectedCycles
open scoped Classical
namespace LinearCycles

theorem component_ball {V : Type} [Fintype V] (D : Digraph V) (x : V) (s : ℕ) :
    Nat.card (relationBall (undirected (component D x)) ⟨x,.refl⟩ s) ≤
      Nat.card (relationBall (undirected D) x s) := by
  have he (s : ℕ) (y : Part D x)
      (h : y ∈ relationBall (undirected (component D x)) ⟨x,.refl⟩ s) :
      y.val ∈ relationBall (undirected D) x s := by
    induction s generalizing y with
    | zero =>
      change y = _ at h
      subst y
      exact rfl
    | succ s ih =>
      obtain ⟨a,ha,h⟩ := h
      refine ⟨a.val,ih _ ha,?_⟩
      rcases h with rfl | h
      · exact Or.inl rfl
      exact Or.inr h
  exact Nat.card_le_card_of_injective
    (fun y => ⟨y.val.val,he s _ y.property⟩)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : relationBall (undirected D) x s => z.val) h))

theorem small_growth_consequences :
    ∃ ε : ℝ, 0 < ε ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ δ : ℝ, 0 < δ ∧
      (∀ (V : Type) [Fintype V] (D : Digraph V), VertexTransitive D →
        (∀ x, (Nat.card (relationBall (undirected D) x s) : ℝ) ≤ ε*(s:ℝ)^3) →
        (longestPath D : ℝ) ≤ δ⁻¹ * circumference D) ∧
      (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x : V), 3 ≤ Nat.card V →
        G.Connected → TransitiveGraph G →
        (Nat.card (relationBall G.Adj x s) : ℝ) ≤ ε*(s:ℝ)^3 →
        ∃ C : Cycle G.Adj, 3 ≤ C.length ∧ δ * (Nat.card V : ℝ) ≤ C.length) := by
  obtain ⟨ε,hε,s₀,hs⟩ := small_growth
  refine ⟨ε,hε,s₀,?_⟩
  intro s h
  obtain ⟨δ,hδ,hD⟩ := hs s h
  refine ⟨δ,hδ,?_,?_⟩
  · intro V _ D ht hb
    refine path_consequence_of_local hδ fun x hx => hD _ (component D x) ⟨x,.refl⟩ hx
      (component_connected ht x) (component_transitive ht x) ?_
    exact (Nat.cast_le.mpr (component_ball D x s)).trans (hb x)
  intro V _ G x hn hc ht hb
  have he : undirected G.Adj = G.Adj := by
    funext a b
    exact propext ⟨fun h => h.elim id (fun h => h.symm),Or.inl⟩
  obtain ⟨C,hC⟩ := hD V G.Adj x (by omega) (symmetric_connected G hc)
    (symmetric_transitive G ht) (by rw [he]; exact hb)
  obtain ⟨C',hl,h'⟩ := symmetric_circumference G hn hc ht C
  exact ⟨C',hl,hC.trans (by exact_mod_cast h')⟩

end LinearCycles
