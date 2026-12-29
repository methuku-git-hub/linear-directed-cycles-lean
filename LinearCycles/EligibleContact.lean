module

public import LinearCycles.ActualLedger
public import LinearCycles.EligibleOffers

/-! For eligible turns the clipping does not change the actual contact. Turns on four distinct arcs have disjoint marked sites. -/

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
variable (h₀ : G.FirstDraw (turnCosts a h) D₂ n x R₀)
  {S : Finset ↥(G.board (turnCosts a h) x w)}
  (hu : (G.ledger a h w hs h₀).Sound S)

def meeting (x : Draw X s.turn.Ω) := pairCharge ends (G.payment c x)

include hu

theorem eligible_meet (hq : q ∈ (G.ledger a h w hs h₀).eligible S)
    (ht : t ∈ (G.ledger a h w hs h₀).eligible S) :
    G.meeting (turnCosts a h) x q t < contactCut s.size ∧
    (G.ledger a h w hs h₀).value q (.inl t) = G.meeting (turnCosts a h) x q t := by
  let L := G.ledger a h w hs h₀
  have ht' : t ∈ G.pool (turnCosts a h) x (unionArcs R₀) := L.eligible_pool _ ht
  have he : L.value q (.inl t) =
      min (G.meeting (turnCosts a h) x q t) (contactCut s.size) := by
    change G.tariff _ _ _ q (.inl t) = _
    rw [tariff,ite_eq_left ht']
    rfl
  have hh := L.eligible_pair hu ht hq
  rw [he] at hh
  have hm := (min_lt_iff.mp hh).resolve_right (lt_irrefl _)
  exact ⟨hm,he.trans (min_eq_left hm.le)⟩

theorem eligible_contacts (ht : t ∈ (G.ledger a h w hs h₀).eligible S) :
    ∑ q ∈ (G.ledger a h w hs h₀).eligible S, G.meeting (turnCosts a h) x q t <
      orderCap s.size := by
  refine lt_of_eq_of_lt (sum_congr rfl fun q hq => ?_)
    ((G.ledger a h w hs h₀).eligible_total hu (.inl t))
  exact (G.eligible_meet a h hs w h₀ hu hq ht).2.symm

theorem eligible_disjoint (hq : q ∈ (G.ledger a h w hs h₀).eligible S)
    (ht : t ∈ (G.ledger a h w hs h₀).eligible S) (hqt : Disjoint (ends q) (ends t))
    {z z' : s.turn.Ω} (hz : Sampling.record G.Z G.weight G.T q x = some z)
    (hz' : Sampling.record G.Z G.weight G.T t x = some z') :
    Disjoint ((turnCosts a h).H z) ((turnCosts a h).H z') := by
  have he := (G.eligible_meet a h hs w h₀ hu hq ht).1
  have h₁ : contactCut s.size ≤ 1 := rpow_le_one_of_one_le_of_nonpos G.scales.one (by norm_num)
  rw [meeting,pairCharge,ite_eq_left hqt] at he
  refine disjoint_left.mpr fun v hv hv' => ?_
  have hh := (single_le_sum (fun i _ => mul_nonneg (G.payment_nn (turnCosts a h) x q i)
    (G.payment_nn (turnCosts a h) x t i)) (mem_univ v)).trans_lt (he.trans_le h₁)
  simp only [payment,Sampling.load,hz,hz',Paths.extend] at hh
  exact hh.not_ge (one_le_mul_of_one_le_of_one_le ((turnCosts a h).covers _ _ hv)
    ((turnCosts a h).covers _ _ hv'))

end Network
end Selection

end LinearCycles.Pieces
end
