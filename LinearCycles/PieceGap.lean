module

public import LinearCycles.SiteFrequency

/-! The distance test applies in every positive representative of a core. In particular, a vertex cannot reappear a cutoff or more pieces away. -/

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
open Sites
variable {D₂ : ℕ}
namespace Core
variable (b : s.Core) {o : b.words} {a : Place s.p}

variable {a' : Place s.p} (ho : b.sites.law.mass o ≠ 0)
include ho

theorem geometry (ha : a.1 ≤ a'.1) (hr : a'.1 < b.R)
    (hc : s.p.cutoff ≤ a'.1+1-a.1) :
    best (walkMetric ht e s.p s.w) (coreMap ht e b.frame o a) (coreMap ht e b.frame o a') <
      exp (-(s.p.beta * ((a'.1+1-a.1:ℕ):ℝ))) :=
  (s.live b.idx).terminal_geometry (Cuts.joint_support _ _
    (mem_filter.mp (b.supported ho).2).2.ne') b.frame _ _ ha hr hc _ _

theorem geometry_far (ha : a.1 ≤ a'.1) (hr : a'.1 < b.R)
    (hc : s.p.cutoff ≤ a'.1+1-a.1) (hm : s.size ≤ 10000 * (a'.1+1-a.1)) :
    s.far (coreMap ht e b.frame o a) (coreMap ht e b.frame o a') := by
  refine (b.geometry ho ha hr hc).le.trans (exp_le_exp.mpr (neg_le_neg ?_))
  rw [separation,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by norm_num : (0:ℝ) < 10000)).mpr
    (by exact_mod_cast hm)) s.longest.plan.bounds.beta.le

theorem geometry_repeat (hr : a'.1 < b.R)
    (he : coreMap ht e b.frame o a = coreMap ht e b.frame o a') :
    a'.1 ≤ a.1 + s.p.cutoff := by
  by_contra! h
  have hl := b.geometry (a := a) (a' := a') ho (by omega) hr (by omega)
  rw [he,(walk_light ht e s.p s.w).self] at hl
  have hp := s.longest.plan.bounds.beta
  exact (not_lt_of_ge (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hl

end Core
end Selection

end LinearCycles.Pieces
end
