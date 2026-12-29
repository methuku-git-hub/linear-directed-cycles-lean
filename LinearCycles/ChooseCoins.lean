module

public import LinearCycles.ChooseOffers

/-! State the choice result for any equality decision on the cell index type. This allows subtype indices from a concrete sampled graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (a : Slack K Q k)
variable (C : Rules ↥L (fun _ : ↥L => Bool))
  (hread : C.reads id)
open Region
variable {Z : Type} [Fintype Z] {J : Z → Finset E} {t : Z → ℝ} {R ℓ : ℝ}
  {u : ℕ} {X : Digraph V}
  (hc : CountData (adjacent src dst) J t d R ℓ)
variable [Fintype V]
variable (hv : ∀ v, ((around X (100*(2*u)) v).card:ℝ) ≤ exp (2*ℓ))
  (hf : ∀ z, (fiber src dst true z).card ≤ d)
  (hs : ∀ x, ReachWithin (undirected X) (6*u) (src x) (dst x))
  (hd : RangeBound X u dst C)

def boardDecider (L : Finset (Cell E)) : DecidableEq ↥L := inferInstance

variable [δ : DecidableEq ↥L] (hcost : ∀ i, C.expected (bids L hr) i ≤ r⁻¹/10^6)

include g he hread hcost a hc hs hd hv hf in
theorem choose_coins (hrank : C.rank k) (hl : 12*ℓ ≤ D) (hq : (9+3*R)+7 ≤ Q)
    (F : Law.Family V (fun _ : ↥L => Bool))
    (hF : F.Bounds (bids L hr) X (2*u) (station dst) (9+3*R) Q) :
    ∃ z, (independent (bids L hr)).mass z ≠ 0 ∧ F.pass z ∧
      Large src dst (offers L z) K D ∧
      ∀ s, Feasible C.uses (fun i => C.fee i z) s →
        ∀ l U, Witness src dst J t D l U → ¬alarm m₀ (offers L z) (blocked C s) K U := by
  cases (Subsingleton.elim (boardDecider L) δ)
  exact choose_offers hr g he a C hread hcost hc hv hf hs hd hrank hl hq F hF

end LinearCycles.Cascade
end
