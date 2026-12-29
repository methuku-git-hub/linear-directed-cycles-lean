module

public import LinearCycles.NetworkFamilies
public import LinearCycles.LocalCondition

/-! Choose one supported sample satisfying the cut, degree and overload tests. A fourth family can be included with the same location, counting and probability bounds. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (hr : ReserveScale s.size)
  (c : s.Costs)
open Allocation
variable {n : ℕ} {x : Draw X s.turn.Ω} {A : Finset (Arc V)}
variable (hs : ProductScale s.size D₂ n)
variable (ha : ArcBudget s.size) (htau : τ ≤ 1/10^40)
open Law Region
variable (hc : Connected X) (hξ : 3*ξ ≤ τ^4)
  (hl : ListHeight γ γ₀ s.size n)
variable (F : Law.Family V (Outcome X s.turn.Ω))

include hg hr hs ha htau hl hc hξ in
theorem draw_all_extra (hf : F.Bounds G.law X (s.size^4) location
    (6*height s.size) (8*height s.size))
    {Z : Draw X s.turn.Ω → Prop} (hZ : CanImpose G.law Z) :
    ∃ x, (independent G.law).mass x ≠ 0 ∧
      (G.balances (turnCosts a h) D₂ n).pass x ∧ G.degrees.pass x ∧
      (G.rows (turnCosts a h)).pass x ∧ F.pass x ∧ Z x := by
  have h₁ := Family.join_bounds _ _ _ (G.balance_bounds a h hg hr hs ha htau hc hξ hl)
    (G.degree_bounds hl)
  have h₂ := Family.join_bounds _ _ _ (G.rows_bounds a h hl) hf
  have hu := Family.join_bounds _ _ _ h₁ h₂
  obtain ⟨x,hx,hp,hz⟩ := Family.choose_extra _ _ hu (by linarith [hl.big]) (by linarith [hl.big]) hZ
  simp only [Family.pass_join] at hp
  exact ⟨x,hx,hp.1.1,hp.1.2,hp.2.1,hp.2.2,hz⟩

include hg hr hs ha htau hl hc hξ in
theorem draw_all (hf : F.Bounds G.law X (s.size^4) location
    (6*height s.size) (8*height s.size)) :
    ∃ x, (independent G.law).mass x ≠ 0 ∧
      (G.balances (turnCosts a h) D₂ n).pass x ∧ G.degrees.pass x ∧
      (G.rows (turnCosts a h)).pass x ∧ F.pass x := by
  obtain ⟨x,hx,ha,hb,hc,hd,_⟩ := G.draw_all_extra a h hg hr hs ha htau hc hξ hl F hf
    (trivial_extra _)
  exact ⟨x,hx,ha,hb,hc,hd⟩

theorem passes_rows (hx : (independent G.law).mass x ≠ 0)
    (hp : (G.rows (turnCosts a h)).pass x) (j : Arc V) (v : V) :
    ¬ G.overloaded (turnCosts a h) j v x :=
  fun he => hp v ⟨j,G.overload_near a h hx he,he⟩

end Network
end Selection

end LinearCycles.Pieces
end
