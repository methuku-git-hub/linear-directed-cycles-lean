module

public import LinearCycles.RootedCost

/-! The actual opening pair sum is proportional to the density multiplier, uniformly over the growing walk scale. The bound also covers equal sites. -/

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

def Core.hit (b : s.Core) (v : V) (o : b.words) := throughSite b.sites.slots (b.sites.visit o) v

theorem Core.hit_unit (b : s.Core) (v : V) (o : b.words) : 0 ≤ b.hit v o ∧ b.hit v o ≤ 1 :=
  throughSite_unit _ _ _

def pairTest (v v' : V) (b : s.Core) (o : b.words) := b.hit v o * b.hit v' o

theorem pairTest_nn (v v' : V) (b : s.Core) (o : b.words) : 0 ≤ pairTest v v' b o :=
  mul_nonneg (b.hit_unit _ _).1 (b.hit_unit _ _).1

def factor (u C : ℕ) (α : ℝ) (r : ℝ) :=
  spreadConstant u (u^60) C α * exp (-(spreadRate α C*r))

theorem factor_nn (ha : 0 < α) : 0 ≤ factor u C α r :=
  mul_nonneg (spreadConstant_pos _ _ _ ha).le (exp_pos _).le

theorem price_pair (hr : 0 ≤ r) (he : best (walkMetric ht e s.p s.w) v v' ≤ exp (-r))
    (hi : ∀ b o, f b o ≤ pairTest v v' b o) (i : s.Length) (h : s.long (len i.val)) :
    s.average (price v D₂ F₀ ∅ hf) i h ≤ factor u C α r * s.size := by
  rw [price_average,card_empty,pow_zero,one_mul]
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.length_le i))
    (factor_nn s.trial.plan.wide.alpha))
  refine (mul_le_mul_of_nonneg_left ((s.family i).pair_mean (s.fit i) (s.live i)
    (s.dimensions (s.live i)).smooth.fits hr he (fun g z => hi ⟨i,h,g,z⟩)) hn.le).trans_eq ?_
  unfold factor
  field_simp

namespace Network
variable (G : s.Network γ γ₀ τ ξ)

theorem opening_pair (hr : 0 ≤ r) (he : best (walkMetric ht e s.p s.w) v v' ≤ exp (-r))
    (d D₂ F₀ : ℕ) :
    Stage.average (G.firstEvents v d) F₀ (charge v d D₂ (pairTest_nn v v' (s := s))) ∅ ≤
    512 * γ₀ * factor u C α r := by
  refine (G.price_bound (pairTest_nn v v') (mul_nonneg (factor_nn s.trial.plan.wide.alpha)
    (Nat.cast_nonneg s.size)) (price_pair _ hr he (fun _ _ => le_rfl)) d).trans_eq ?_
  have hn : 0 < (s.size:ℝ) := by linarith [G.scales.one]
  unfold arcRate
  field_simp

end Network
end Selection

end LinearCycles.Pieces
end
