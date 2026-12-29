module

public import LinearCycles.PaymentRange
public import LinearCycles.GroupedRules

/-! For the actual conditional paths each of the four constraints has short range on the positive support. This yields the unconditional geometric hypothesis of the cut-list lemma. -/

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
variable {q : Turn V} {j : Arc V} {z : s.turn.Ω}
  (hx : (Law.independent G.law).mass x ≠ 0)

theorem broken_near (hb : broken G.Z G.weight G.T q x ≠ 0) :
    spread X (s.size^4) (ends q) := by
  unfold broken at hb
  split at hb <;> [skip; contradiction]
  next hl =>
    refine ⟨q.1.2,fun i hi => ?_⟩
    rcases (ends_pair _ _).mp hi with rfl|rfl
    · have hs := arc_span G.frame.c G.frame.pr G.frame.st G.frame.hb G.frame.hp
        G.frame.small G.frame.span e
      exact (hs.under _ _ ((mem_arcs _).mp hl.1).2).mono (by omega)
    rw [hl.2.2.1]
    exact .refl _ _

theorem grouped_rules (D₂' n : ℕ) :
    grouped X (s.size^4) G.law (G.rules (turnCosts a h) D₂' n) := by
  refine grouped_plus _ _ _ (grouped_plus _ _ _ ?_ ?_) (grouped_plus _ _ _ ?_ ?_)
  · intro x hx i hi
    refine product_spread (U := fun j => {j}) (n := 1) (a₀ := 4) (r₀ := 1/10)
      (Y := flags (G.flagged (turnCosts a h))) (x := x) ?_ hi
    intro j v hf b hb
    rw [mem_singleton.mp hb]
    exact G.flagged_near a h hx (by by_contra hn; exact hf (ite_eq_right hn))
  · intro x _ i hi
    exact G.broken_near (div_ne_zero_iff.mp hi).1
  · intro x hx i hi
    exact product_spread (U := ends) (n := 1) (a₀ := 4) (r₀ := pairCap s.size)
      (Y := G.allFees (turnCosts a h)) (x := x)
      (fun _ _ hh _ hj => G.all_near a h hx hh hj) hi
  intro x hx i hi
  exact product_spread (U := ends) (n := n) (a₀ := minimumFee s.size D₂')
    (r₀ := residualCap s.size) (Y := G.fees (turnCosts a h)) (x := x)
    (fun _ _ hh _ hj => G.fees_near a h hx hh hj) hi

theorem rules_short (n : ℕ) :
    Short X (s.size^4) (G.activeRules (turnCosts a h) D₂ n).uses :=
  short_discard _ _ (G.grouped_rules a h D₂ n)

end Network
end Selection

end LinearCycles.Pieces
end
