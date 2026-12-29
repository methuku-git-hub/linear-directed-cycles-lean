module

public import LinearCycles.EligibleContact

/-! The per-site tariff majorizes all the middle charges from a turn, except at the two arc reservations. Clipping preserves this majorization. -/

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
open Sites Filter

def SmallMiddle (N : ℕ) := 18*(inflation N * reserveLevel N) ≤ contactCut N

theorem small_middle : ∀ᶠ N in atTop, SmallMiddle N := by
  filter_upwards [eventually_ge_atTop 1,
    scale_compare 18 (by norm_num : (1:ℝ)/20000 + -(1/100) < -35/10000)] with N hn hc
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [rpow_add hp,rpow_neg hp.le] at hc
  exact hc

def interior (s : Selection ht e α ε C B u) (D₂ : ℕ) (z : s.turn.Ω) (v : V) :=
  ∑ i : s.Index z, (s.atIndex z i).sites.charge s.size D₂ v

theorem interior_le (z : s.turn.Ω) (v : V) :
    interior s D₂ z v ≤ 18*(inflation s.size * reserveLevel s.size) := by
  have h (i : s.Index z) :
      (s.atIndex z i).sites.charge s.size D₂ v ≤ inflation s.size * reserveLevel s.size := by
    rw [Sites.Family.charge]
    split
    next hh =>
      exact mul_le_mul_of_nonneg_left (((s.atIndex z i).sites.mem_middle.mp hh).2)
        (by unfold inflation; positivity)
    unfold inflation reserveLevel; positivity
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.width z)
    (by unfold inflation reserveLevel; positivity)

def exposed (x : Draw X s.turn.Ω) (q : Turn V) (v : V) :=
  v ∈ G.flagged c q.1 (choices x q.1) ∨ v ∈ G.flagged c q.2 (choices x q.2)

def siteLoad (D₂ : ℕ) (x : Draw X s.turn.Ω) (q : Turn V) (v : V) :=
  if G.exposed c x q v then 0 else Sampling.load G.Z G.weight G.T (fun z => interior s D₂ z v) x q

variable (hm : SmallMiddle s.size)
include hm

theorem site_paid (q : Turn V) (v : V) :
    G.siteLoad (turnCosts a h) D₂ x q v ≤ G.tariff (turnCosts a h) x A q (.inr v) := by
  rw [siteLoad]
  split
  · exact G.tariff_nn _ _ _
  next hx =>
    unfold exposed at hx
    rw [tariff,outside,fees,Sampling.thin,ite_eq_right hx,div_mul_cancel₀ _ G.degree_pos.ne']
    simp only [Sampling.load]
    cases Sampling.record G.Z G.weight G.T q x with
    | none =>
      exact le_min le_rfl (by change 0 ≤ contactCut _; unfold contactCut; positivity)
    | some z => exact le_min (middle_paid a h z v) ((interior_le z v).trans hm)

include hu in
theorem eligible_site (v : V) :
    ∑ q ∈ (G.ledger a h w hs h₀).eligible S, G.siteLoad (turnCosts a h) D₂ x q v <
       orderCap s.size :=
  (sum_le_sum fun q _ => G.site_paid a h hm q v (A := unionArcs R₀)).trans_lt
    ((G.ledger a h w hs h₀).eligible_total hu (.inr v))

end Network
end Selection

end LinearCycles.Pieces
end
