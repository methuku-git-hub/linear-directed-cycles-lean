module

public import LinearCycles.TourSelection
public import LinearCycles.Component
public import LinearCycles.Undirected

/-! The linear lower bound of Li and Methuku. The sampling and packing alternatives use the same choice of parameters. The selected scale is taken after all constants have been fixed. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Real Filter
open scoped Classical

open Pieces Pieces.Selection Pieces.Selection.Network.PairedTour

/-- The bound also holds if loops are allowed. A cycle still has at least two vertices. -/
theorem linear_cycle :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
        ∃ C : Cycle X, δ * (Nat.card V:ℝ) ≤ C.length := by
  obtain ⟨γ,_,ε,u,h⟩ := packing_alternative
  let α : ℝ := 1/10^100
  let C : ℕ := 10^6
  let ω := min 1 (spreadRate α C / 200)
  have ha : 0 < α := by unfold α; positivity
  have ho : 0 < ω := lt_min zero_lt_one (div_pos (spreadRate_pos ha C) (by norm_num))
  have ho' : 200*ω ≤ spreadRate α C :=
    (le_div_iff₀' (by norm_num : (0:ℝ) < 200)).mp (min_le_right _ _)
  obtain ⟨t,ht',hm,hh⟩ := h u le_rfl (visitLimit α u) ω
    (by unfold visitLimit; positivity) ho (min_le_left _ _)
  obtain ⟨P⟩ := calibrate ho (min_le_left _ _) ho' hm u
  obtain ⟨η,hη,hη',hw⟩ := hh P.J₀ P.d P.D₂ P.F₀ P.powers (P.c/2) (half_pos P.density)
  obtain ⟨L,hL⟩ := eventually_atTop.1 P.scale
  obtain ⟨δ,hδ,hd⟩ := hw η hη le_rfl L
  refine ⟨δ,hδ,?_⟩
  intro V _ X hn hc ht
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp
    (by rw [← Nat.card_eq_fintype_card]; omega : 0 < Fintype.card V)
  rcases hd V X e hn hc ht with h|⟨s,hs,_,G,h,hg,h₁,_,p,_,_,he⟩
  · exact h
  obtain ⟨S,hS,hF⟩ := hL s.size hs.le V (routeGauge (walkMetric ht e s.p s.w) s.size ω
    (walk_light _ _ _ _) (walk_symm _ _ _ _) P.pos)
  obtain ⟨w⟩ := p.can_pack P hS hF h₁
  exact (he.false w).elim

/-- Theorem 1.2 with the loopless convention of the manuscript. -/
theorem directed_linear : DirectedLinear := by
  obtain ⟨δ,hδ,h⟩ := linear_cycle
  exact ⟨δ,hδ,fun V _ D hn _ => h V D hn⟩

/-- The same absolute constant gives the undirected bound and the comparison
of path and cycle lengths, including disconnected vertex-transitive digraphs. -/
theorem linear_consequences :
    ∃ δ : ℝ, 0 < δ ∧ LinearBound δ ∧
      (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        3 ≤ Nat.card V → G.Connected → TransitiveGraph G →
        ∃ C : Cycle G.Adj, 3 ≤ C.length ∧ δ * (Nat.card V:ℝ) ≤ C.length ∧
          C.length ≤ Nat.card V) ∧
      (∀ (V : Type) [Fintype V] (D : Digraph V), Loopless D → VertexTransitive D →
        (longestPath D:ℝ) ≤ δ⁻¹ * circumference D) := by
  obtain ⟨δ,hδ,h⟩ := directed_linear
  exact ⟨δ,hδ,h,fun _ _ G => undirected_consequence G h,
    fun _ _ _ => path_consequence hδ h⟩

end LinearCycles
end
