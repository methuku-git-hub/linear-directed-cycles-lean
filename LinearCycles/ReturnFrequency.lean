module

public import LinearCycles.PairPrice
public import LinearCycles.CoreRange
public import LinearCycles.ReturnEndpoints
public import LinearCycles.ReturnProduct

/-! All visits on the untrimmed word after its first letter are counted, including the two fixed ends. Pooling the class laws recovers the stationary two-site bound without a loss from conditioning. -/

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
variable {s} {v v' : V}
open Guards Cuts Extraction Encounters Sampling.Returns

namespace Core
variable (b : s.Core)

def wholeHit (v : V) (o : b.words) :=
  throughSite (coreSlots s.p b.R 1 0) (coreMap ht e b.frame o) v

def frequency (v : V) := b.sites.law.mean (b.wholeHit v)
def common (v v' : V) := b.sites.law.mean (fun o => b.wholeHit v o * b.wholeHit v' o)

theorem frequency_nn (v : V) : 0 ≤ b.frequency v :=
  b.sites.law.ge_zero fun _ => (throughSite_unit _ _ _).1

theorem common_nn (v v' : V) : 0 ≤ b.common v v' :=
  b.sites.law.ge_zero fun _ => mul_nonneg (throughSite_unit _ _ _).1 (throughSite_unit _ _ _).1

theorem common_self (v : V) : b.common v v = b.frequency v := by
  refine b.sites.law.congr fun o _ => ?_
  unfold wholeHit throughSite
  split <;> norm_num

end Core

variable {t : ℝ}

theorem average_common (ht' : 0 ≤ t) (hd : best (walkMetric ht e s.p s.w) v v' ≤ exp (-t))
    (i : s.Length) (h : s.long (len i.val)) :
    s.average (fun b => b.common v v') i h ≤ factor u C α t * s.size := by
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.length_le i))
    (factor_nn s.trial.plan.wide.alpha))
  refine le_trans (mul_le_mul_of_nonneg_left ((s.family i).pool
    (G₀ := fun y => wholeVisit ht e v y * wholeVisit ht e v' y)
    (fun _ => mul_nonneg (throughSite_unit _ _ _).1 (throughSite_unit _ _ _).1) ?_) hn.le) ?_
  · intro g z
    simp only [Core.common,Core.sites,CoreClass.sites,classLaw_mean]
    exact le_rfl
  · refine (mul_le_mul_of_nonneg_left ((s.live i).stationary_sites
      (s.dimensions (s.live i)).smooth.fits ht' hd (Y := fun _ => coreSlots s.p (len i.val) 1 0)
      (fun _ => Subset.rfl)) hn.le).trans_eq ?_
    unfold factor
    field_simp


theorem average_frequency (v : V) (i : s.Length) (h : s.long (len i.val)) :
    s.average (fun b => b.frequency v) i h ≤ spreadConstant u (u^60) C α * s.size := by
  have hd : best (walkMetric ht e s.p s.w) v v ≤ exp (-0) := by
    rw [neg_zero,exp_zero]
    exact (walk_light ht e s.p s.w).one _ _
  simpa only [Core.common_self,factor,mul_zero,neg_zero,exp_zero,mul_one] using
    average_common (s := s) le_rfl hd i h

end Selection

end LinearCycles.Pieces
end
