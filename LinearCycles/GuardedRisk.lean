module

public import LinearCycles.GuardedTail
public import LinearCycles.TurnResidual

/-! In the first sample each fixed arc and site have exponentially small probability of excessive residual load. We allow ten times the watch cutoff and include that constant in the product scale. -/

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

def overloaded (c : s.Costs) (b : Arc V) (v : V) (x : Draw X s.turn.Ω) :=
  10*watchCut s.size ≤ ∑ q with b ∈ ends q, G.fees c q v x

theorem small_of_pass (hp : ∀ b v, ¬ G.overloaded c b v x) : G.smallRows c x :=
  fun b v => (lt_of_not_ge (hp b v)).le

theorem load_exponent {N : ℕ} (hN : 200 ≤ N) :
    (N:ℝ)^20 ≤ 10*watchCut N/(2*(2*(36/degreeScale N))) := by
  have hn : (200:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 1 ≤ (N:ℝ) := by linarith
  have h₀ : 0 < (N:ℝ) := by linarith
  have hw : (N:ℝ)⁻¹ ≤ watchCut N :=
    (Real.rpow_neg_one _).symm.trans_le (rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by norm_num)) (by unfold degreeScale; positivity))
  have he : (N:ℝ) ≤ (N:ℝ)^79 := le_self_pow₀ h₁ (by decide)
  unfold degreeScale
  field_simp
  linarith only [he,hn]

theorem overload_risk (b : Arc V) (v : V) :
    (Law.independent G.law).prob (G.overloaded (turnCosts a h) b v) ≤
      exp (-((s.size:ℝ)^20)) := by
  have hd : 0 < degreeScale s.size := by rw [← G.scales.degree]; exact G.normalized
  have ht : 0 < watchCut s.size := by
    have := zero_lt_one.trans_le G.scales.one
    unfold watchCut
    positivity
  refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg (load_exponent G.scales.large)))
  refine guarded_tail (Z := G.Z) (W := G.weight) (T := G.T) (H := G.flagged (turnCosts a h))
    s.turn.paths G.rates b ht hd (turnCosts a h).nn
    (fun z v => turn_unit a h v z) ?_ v
  intro u w hw
  rw [← G.scales.degree]
  exact le_of_not_gt (fun hu => hw ((mem_watch _ _ _ _ _ _ _ _ _ _ _).mpr hu))

end Network
end Selection

end LinearCycles.Pieces
end
