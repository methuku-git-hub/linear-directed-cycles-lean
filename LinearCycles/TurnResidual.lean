module

public import LinearCycles.TurnProduct

/-! Use the product capacity on retained arcs to control each site. Outside the first reservations no charge was removed, so the bound applies to all recorded turns surviving on these arcs. -/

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

def smallRows (c : s.Costs) (x : Draw X s.turn.Ω) :=
  ∀ b v, (∑ q with b ∈ ends q, G.fees c q v x) ≤ 10*watchCut s.size

def productLimit (c : s.Costs) (D₂ n : ℕ) (x : Draw X s.turn.Ω) (A : Finset (Arc V)) :=
  limited (footprint ends) (fun t => G.tupleFee c D₂ n t x) A

set_option maxHeartbeats 550000 in
include hs in
theorem residual (hc : G.smallRows (turnCosts a h) x)
    (hl : G.productLimit (turnCosts a h) D₂ n x A) (v : V) :
    ∑ q ∈ Allocation.inside ends A, G.fees (turnCosts a h) q v x < residualCap s.size := by
  have hp := hs.positive
  have hd : 0 < degreeScale s.size := by unfold degreeScale; positivity
  refine residual_load (A := A) (n := n) ends end_rank
    (by unfold minimumFee Sites.cutoff; positivity : 0 < minimumFee s.size D₂)
    (by unfold residualCap; positivity : 0 < residualCap s.size)
    (by unfold watchCut; positivity : 0 ≤ 10*watchCut s.size)
    (fun i w => G.fees_nn (turnCosts a h) i w x) ?_ ?_ hs.overlap hl v
  · intro q v hq
    exact thin_floor (Z := G.Z) (W := G.weight) (T := G.T) (x := x) (F := (turnCosts a h).F)
      (G.flagged (turnCosts a h)) hd (fun z w => turn_floor a h w (z := z)) q v hq
  intro b w
  refine le_trans ?_ (hc b w)
  simp only [Finset.sum_filter,Allocation.inside]
  refine sum_le_sum fun q _ => ?_
  have hn := G.fees_nn (turnCosts a h) q w x
  by_cases he : ends q ⊆ A <;> by_cases hm : b ∈ ends q <;> simp [he,hm,hn]

variable {out : Turn V → Option s.turn.Ω}
theorem residual_compare (ho : G.retained x out) (ha : ∀ q z, out q = some z → ends q ⊆ A)
    (v : V) (hv : v ∉ (G.firstGuard hg hr c).allSites x) :
    (∑ q, Paths.extend (fun z => c.F z v) (out q)) / degreeScale s.size ≤
      ∑ q ∈ Allocation.inside ends A, G.fees c q v x := by
  rw [G.first_all] at hv
  have hh (b : Arc V) : v ∉ G.flagged c b (choices x b) := fun h' => hv (Exists.intro b h')
  rw [Finset.sum_div,Allocation.inside,Finset.sum_filter]
  refine sum_le_sum fun q _ => ?_
  cases he : out q with
  | none =>
    rw [Paths.extend,zero_div]
    split
    · exact G.fees_nn c q v x
    exact le_rfl
  | some z =>
    rw [ite_eq_left (ha q z he),fees,Sampling.thin,ite_eq_right (not_or.mpr ⟨hh _,hh _⟩),
      load,ho q z he]

include hs in
theorem after_product (hc : G.smallRows (turnCosts a h) x)
    (hl : G.productLimit (turnCosts a h) D₂ n x A)
    (ho : G.retained x out) (ha : ∀ q z, out q = some z → ends q ⊆ A) :
    Residual (turnCosts a h) ((G.firstGuard hg hr (turnCosts a h)).allSites x) out :=
  fun v hv => (G.residual_compare hg hr (turnCosts a h) ho ha v hv).trans (G.residual a h hs hc hl v).le

end Network
end Selection

end LinearCycles.Pieces
end
