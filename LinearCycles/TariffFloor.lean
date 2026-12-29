module

public import LinearCycles.OfferTariff

/-! The least possible positive load works for both kinds of tests at an offer. -/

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
open Sites

theorem payment_floor (q : Turn V) (v : V) (hp : G.payment (turnCosts a h) x q v ≠ 0) :
    cutoff s.size D₂ ≤ G.payment (turnCosts a h) x q v := by
  obtain ⟨z,hz,hn⟩ := load_witness hp
  rw [payment,Sampling.load,hz]
  exact turn_floor a h v hn

theorem outside_floor (q : Turn V) (v : V) (hp : G.outside (turnCosts a h) x q v ≠ 0) :
    cutoff s.size D₂ ≤ G.outside (turnCosts a h) x q v := by
  have he := (mul_ne_zero_iff.mp hp).1
  exact (div_le_iff₀ G.degree_pos).mp
    (thin_floor (Z := G.Z) (W := G.weight) (T := G.T) (x := x) (F := (turnCosts a h).F)
      (G.flagged (turnCosts a h)) G.degree_pos (fun z w => turn_floor a h w (z := z)) q v he).1

theorem tariff_floor (q : Turn V) (k : Turn V ⊕ V)
    (ht : G.tariff (turnCosts a h) x A q k ≠ 0) :
    offerFloor s.size D₂ ≤ G.tariff (turnCosts a h) x A q k := by
  have hl : 1 ≤ D₂ := le_trans (by decide : 1 ≤ 2) a.sites.degree
  cases k with
  | inl t =>
    rw [tariff] at ht ⊢
    split at ht
    next hi =>
      rw [ite_eq_left hi]
      exact paired_floor h.one hl (G.payment_nn _ x) (fun i v => G.payment_floor a h i v) ht
    exact (ht rfl).elim
  | inr v =>
    have he := lt_of_le_of_ne (G.tariff_nn _ q _) (Ne.symm ht)
    rw [tariff] at he ⊢
    obtain ⟨hu,hv⟩ := floor_compare h.one hl
    exact le_min (hu.trans (G.outside_floor a h q v (lt_min_iff.mp he).1.ne')) (hu.trans hv)

end Network
end Selection

end LinearCycles.Pieces
end
