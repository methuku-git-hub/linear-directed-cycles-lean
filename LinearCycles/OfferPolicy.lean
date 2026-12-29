module

public import LinearCycles.FirstRootTest
public import LinearCycles.OfferPartners

/-! Use the two offer tests with the chosen degree and offer scales. Both transfer estimates count only records surviving from the arc experiment. -/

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
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
variable {r : ℝ} (hf : ∀ b o, 0 ≤ f b o)
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M) (hi : ∀ b o, f b o ≤ expTest v ω t U z b o)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (out : Turn V → Option s.turn.Ω) (allow : ι → Finset (Turn V)) {x : Draw X s.turn.Ω}

def retained (x : Draw X s.turn.Ω) (out : Turn V → Option s.turn.Ω) :=
  ∀ q z, out q = some z → Sampling.record G.Z G.weight G.T q x = some z

include G in
theorem offer_ratio :
    1 ≤ (arcRate γ₀ s.size * massScale γ₀ s.size) / offerSize s.size := by
  rw [G.scales.degree,le_div_iff₀ (lt_of_lt_of_le zero_lt_one G.scales.offers.1),one_mul]
  exact G.scales.offers.2.trans (le_self_pow₀ G.scales.one (by decide : 100 ≠ 0))

def offerLaw (ι : Type) := bids ι G.offer_ratio

def undivided (ι : Type) [DecidableEq ι] (out : Turn V → Option s.turn.Ω) (v : V) (d : ℕ) :
    Events (G.offerLaw ι) (s.Keys v d) :=
  fixed ι G.offer_ratio out (s.Row v d)

def byOffer (out : Turn V → Option s.turn.Ω) (allow : ι → Finset (Turn V)) (v : V) (d : ℕ) :
    Events (G.offerLaw ι) (ι × s.Keys v d) :=
  offers out allow (s.Row v d) G.scales.offers.1 G.offer_ratio

theorem fixed_transfer (hs : G.retained x out) (v : V) (d : ℕ) :
    Stage.linked (G.firstEvents v d) (G.undivided ι out v d) x id (degreeScale s.size) := by
  rw [← G.scales.degree]
  exact fixed_link s.turn.paths G.rates out G.offer_ratio G.normalized (s.Row v d) hs

theorem offered_transfer (hs : G.retained x out)
    (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10) (v : V) (d : ℕ) :
    Stage.linked (G.firstEvents v d) (G.byOffer out allow v d) x Prod.snd (10^10) :=
  offers_link s.turn.paths G.rates out allow G.scales.offers.1 G.offer_ratio G.normalized
    (s.Row v d) hs hc

theorem offered_forecast (hc : ∀ i, (allow i).card ≤ 10^10) (v : V) (d : ℕ)
    (J : ℕ → ι) (n : ℕ) (y : ι → Bool) :
    Stage.partners (G.byOffer out allow v d) J n s.size y :=
  offer_partners out allow G.scales.offers.1 G.offer_ratio (s.rows v d) hc G.scales.large J n y

include G in
theorem cost_le : (10:ℝ)^10 ≤ (s.size:ℝ)^100 := by
  have h₀ : (10:ℝ) ≤ s.size := by exact_mod_cast (by have := G.scales.large; omega : 10 ≤ s.size)
  exact (pow_le_pow_left₀ (by norm_num) h₀ _).trans (pow_le_pow_right₀ G.scales.one (by decide))

end Network
end Selection

end LinearCycles.Pieces
end
