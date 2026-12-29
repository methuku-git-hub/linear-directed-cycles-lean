module

public import LinearCycles.AdditionalPrices

/-! An individual stopped sum in the first experiment has exponentially small failure probability. At a draw passing the degree, individual and aggregate tests it yields the stated closing estimate. -/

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

include a ht' hv hi hg

theorem opening_bound (d : ℕ) (A : Finset (Place s.p × V)) :
    Stage.average (G.firstEvents v d) F₀ (charge v d D₂ hf) A ≤ (s.size:ℝ)^4 := by
  have hn : (10000:ℝ) ≤ s.size := by exact_mod_cast a.last.high
  have hN := G.scales.one
  refine le_trans ?_ (pow_le_pow_right₀ hN (by decide : 2 ≤ 4))
  rw [sq]
  rcases A.eq_empty_or_nonempty with rfl|ha
  · refine (G.opening_moment hf a ht' hv hi d).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine (G.opening_positive hf a ht' hv hi (card_pos.mpr ha) d).trans ?_
  have hr : arcRate γ₀ s.size ≤ 1 := (div_le_self G.scales.pos.le hN).trans hg
  exact mul_le_mul (by linarith) ((inv_le_one_of_one_le₀
    (one_le_pow₀ hN : 1 ≤ (s.size:ℝ)^(10*F₀))).trans hN)
      (by unfold Sites.cutoff; positivity) (by positivity)

def firstBad (A : Finset (Place s.p × V)) :=
  s₁.badSum (s.families a.sites v d) (G.firstEvents v d) (charge v d D₂ hf)
    (one_le_exp_iff.mpr (by norm_num)) d J₀ A

include he hd
theorem first_risk (A : Finset (Place s.p × V)) :
    (Law.independent G.law).prob (G.firstBad hf a s₁ (v := v) (d := d) (J₀ := J₀) A) ≤
      exp (-((s.size:ℝ)^20)) :=
  s₁.sum_risk (s.families a.sites v d) (G.firstEvents v d) (charge v d D₂ hf)
    (one_le_exp_iff.mpr (by norm_num)) hd (Stage.fits _ a.last.large
      (G.opening_bound hf a ht' hv hi hg d) J₀) he A

theorem first_ok (hs : sparse G.Z (degreeScale s.size) x)
    (hx : ∀ k : s.Keys v d, s₁.passed (start_rows hf a ht' hv hi k).toStarts.ready x)
    (hb : ∀ A, ¬ G.firstBad hf a s₁ (v := v) (d := d) (J₀ := J₀) A x) :
    s₁.firstPassed (G.firstEvents v d) (charge v d D₂ hf) J₀ x :=
  s₁.first_test (G.firstEvents v d) (s.families a.sites v d) he (start_rows hf a ht' hv hi)
    hx hd (G.opening_bound hf a ht' hv hi hg d) (G.partners v d hs J n) hb

end Network
end Selection

end LinearCycles.Pieces
end
