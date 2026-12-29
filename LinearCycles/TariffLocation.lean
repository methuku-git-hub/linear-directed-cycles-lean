module

public import LinearCycles.BidAllocation
public import LinearCycles.PaymentRange

/-! A nonzero site tariff is local. A nonzero pair tariff has a common paying site within fifteen base radii of both turn centers. -/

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
variable {R₀ : Bool → Finset (Arc V)} (w : ExitWiring R₀)
  (a₀ : PartnerScale s.size) (hd : G.FirstDraw c D₂ n x R₀)
variable {q t : Turn V} {k : Turn V ⊕ V}
variable (hx : (Law.independent G.law).mass x ≠ 0)

def anchor : Turn V ⊕ V → V
  | .inl q => q.1.2
  | .inr v => v

include hx in
theorem pay_near (hv : G.payment (turnCosts a h) x q v ≠ 0) :
    ReachWithin (undirected X) (15*s.size^4) q.1.2 v := by
  have hh := G.charged_near a h hx hv ((ends_pair q q.2).mpr (.inr rfl))
  obtain ⟨z,hz,_⟩ := load_witness hv
  rw [(active_pair hz).1.2.2.1] at hh
  exact hh

include hx in
theorem tariff_near (ht : G.tariff (turnCosts a h) x A q k ≠ 0) :
    ReachWithin (undirected X) (30*s.size^4) q.1.2 (anchor k) := by
  have hc : 0 ≤ contactCut s.size := by unfold contactCut; positivity
  cases k with
  | inl t =>
    have hh : pairCharge ends (G.payment (turnCosts a h) x) q t ≠ 0 := by
      intro he
      apply ht
      simp [tariff,clipped,he,min_eq_left hc]
    unfold pairCharge at hh
    split at hh
    · obtain ⟨v,_,he⟩ := exists_ne_zero_of_sum_ne_zero hh
      exact ((G.pay_near a h hx (left_ne_zero_of_mul he)).trans
        (reverse_underlying (G.pay_near a h hx (right_ne_zero_of_mul he)))).mono (by omega)
    contradiction
  | inr v =>
    have hh : G.outside (turnCosts a h) x q v ≠ 0 :=
      fun he => ht (by simp [tariff,he,min_eq_left hc])
    have hp := (lt_of_le_of_ne (G.outside_range (turnCosts a h) x q v).1 hh.symm).trans_le
      (G.outside_range (turnCosts a h) x q v).2
    exact (G.pay_near a h hx hp.ne').mono (by omega)


end Network
end Selection

end LinearCycles.Pieces
end
