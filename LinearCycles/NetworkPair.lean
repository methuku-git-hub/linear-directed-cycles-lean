module

public import LinearCycles.NetworkMoment

/-! Pass from the offered sum to all possible turns. Restoring the witness window and dividing by the offer scale leaves a distance-decaying main term and a uniform power error. -/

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
    {J₀ n : ℕ} {ρ δ : ℝ} {E : Experiment G.law V ρ δ s.size} {J : ℕ → Coordinate V}
    (s₁ : Stage E s.p J n F₀ D₂) (he : Exponents J₀ d D₂ F₀)
    (hd : δ ≤ 1/10) {x : Draw X s.turn.Ω}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n' : ℕ} {ρ' δ' : ℝ} {E' : Experiment (G.offerLaw ι) V ρ' δ' s.size}
    {J' : ℕ → ι} (s₂ : Stage E' s.p J' n' F₀ D₂)
    (hd' : δ' ≤ 1/10) {y : ι → Bool}
variable (out : Turn V → Option s.turn.Ω) (allow : ι → Finset (Turn V))
  (hs : G.retained x out)

theorem price_error {N J : ℕ} (hn : 200 ≤ N) (hj : 2 ≤ J) :
    (4*10^10+2)*Sites.cutoff N (10*J) ≤ Sites.cutoff N (5*J) := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have h₁ : (4:ℝ)*10^10+2 ≤ (N:ℝ)^(5*J) :=
    (le_trans (by norm_num : (4:ℝ)*10^10+2 ≤ 200^5) (pow_le_pow_left₀ (by norm_num) hu _)).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  unfold Sites.cutoff
  rw [show 10*J = 5*J+5*J by omega,pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact h₁

def pairCoefficient (u C : ℕ) (α γ₀ r : ℝ) := (8*10^10*512)*γ₀*factor u C α r

include he hs
theorem offered_pair (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10)
    (hr : 0 ≤ r) (hdist : best (walkMetric ht e s.p s.w) v v' ≤ exp (-r))
    (hp : s₁.firstPassed (G.firstEvents v d) (charge v d D₂ (pairTest_nn v v')) J₀ x)
    (hq : s₂.firstPassed (G.byOffer out allow v d)
      (s₁.incoming (charge v d D₂ (pairTest_nn v v')) x Prod.snd) J₀ y) :
    (∑ k : s.Keys v d, (∑ o, s₁.finalMass s₂ (s.lists v d k) x y o *
      pairTest v v' (s.coreOf v d k) o) * permitted out allow y k) / offerSize s.size ≤
    pairCoefficient u C α γ₀ r + Sites.cutoff s.size (5*J₀) := by
  have hl := G.offered_transfer out allow hs hc v d
  have hu := (hq ∅).trans
    (s₁.incoming_price (G.firstEvents v d) (G.byOffer out allow v d) hl (by norm_num) hp ∅)
  have he' := price_error G.scales.large (by have := he.initial; omega : 2 ≤ J₀)
  have hk : 0 < offerSize s.size := lt_of_lt_of_le zero_lt_one G.scales.offers.1
  rw [div_le_iff₀ hk]
  refine (s₁.aggregate_pair (v := v) s₂ (G.byOffer out allow v d)
    (fun k => pairTest_nn v v' (s.coreOf v d k)) (idx := Prod.snd) (c := permitted out allow y)
    (fun k => by unfold permitted; split <;> norm_num)
    (offer_cover out allow G.scales.offers.1 G.offer_ratio y)).trans ?_
  rw [mul_left_comm,mul_comm _ (offerSize _)]
  apply mul_le_mul_of_nonneg_left _ hk.le
  unfold Stage.secondPrice at hu
  unfold pairCoefficient
  linarith only [hu,he',G.opening_pair hr hdist d D₂ F₀]

end Network
end Selection

end LinearCycles.Pieces
end
