module

public import LinearCycles.CutRegularity
public import LinearCycles.NestedRatio
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Shrinking an observed interval can only lower its tag sum. The rise
in its score is controlled by the endpoint ratio and the number of deleted pieces. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}

omit [Fintype T] in
theorem smaller_tax (tag : T → ℕ) (x : List T) (hi : i ≤ j) (hj : j ≤ x.length) :
    taxSum tag (part x i j) ≤ taxSum tag x := by
  let S := range (j-i-1)
  have hs : S.image (i+·) ⊆ range (x.length-1) := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    have hh := mem_range.mp hk
    exact mem_range.mpr (by omega)
  unfold taxSum
  rw [part_length _ _ hj]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (f := fun k => (atTag tag x k : ℝ)) hs (fun _ _ _ => Nat.cast_nonneg _))
  rw [sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
  exact sum_congr rfl fun k hk => by
    have := mem_range.mp hk
    rw [tag_part hi (by omega)]

theorem score_sub (α : ℝ) (i j : ℕ) : score α (i+j) ≤ score α i + score α j := by
  unfold score
  rw [Nat.cast_add]
  linarith [Real.rpow_add_le_add_rpow (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j)
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9:ℝ)/10 ≤ 1)]

theorem score_diff (ha : α ≤ 1) (hi : i ≤ j) :
    score α j - score α i ≤ 2*((j-i:ℕ):ℝ) := by
  have hh := score_sub α i (j-i)
  rw [Nat.add_sub_of_le hi] at hh
  linarith [(score_bounds ha (j-i)).2]

theorem info_change {a b J : ℝ} (ha : 0 < a) (hb : 0 < b) (hj : 0 < J) (he : a ≤ J*b) :
    -log b ≤ -log a + log J := by
  have hl := log_le_log ha he
  rw [log_mul hj.ne' hb.ne'] at hl
  linarith

variable (s : Selected ht e p α ε H C u L b w R)
    (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0) (h : a.fits R)
include s hz h

theorem Selected.anchor_start {J : ℝ} (hJ : 0 < J)
    (hh : let D := model ht e p w
          ¬ D.surge 1 (a.anchor R) J (D.observed D.test R) (List.ofFn z)) :
    level ht e p R a w z 0 ≤ 1 + log J + 2*((a.right:ℝ)+2) := by
  let D := model ht e p w
  let x := List.ofFn z
  let v := D.last x
  obtain ⟨h₁,h₂,h₃,_⟩ := Window.bounds h (Nat.zero_le a.left)
  have hh' : D.observed D.test R v ≤ J * D.saved (a.anchor R-1) (D.last (part x 1 (a.anchor R))) :=
    le_of_not_gt hh
  have hp := s.advance.2.1
  have hu : 0 < D.observed D.test R v := by
    rw [← D.observed_eq hp]
    have hr := D.terminal_failed s.pos hp s.debit_pos z
    have he := left_ne_zero_of_mul (div_ne_zero_iff.mp (hr.symm.trans_ne hz)).1
    exact (Law.nonneg _ _).lt_of_ne (Info.has_mass (D.prior hp) (fun u => D.last (List.ofFn u)) z he).symm
  have hc := info_change hu (s.segment hz h₁ h₂ h₃) hJ hh'
  have ht : D.tax (part x 1 (a.anchor R)) ≤ D.tax x :=
    smaller_tax (mark (p := p)) x h₁ (by simpa [x] using h₂)
  have he : R-(a.anchor R-1) = a.right+2 := by
    unfold Window.anchor
    unfold Window.fits at h
    omega
  have hd := score_diff s.plan.wide.upper h₃.le
  rw [he] at hd
  push_cast at hd
  have hw := s.score z hz
  change -log (D.observed D.test R v) + D.tax x < Pieces.score α R + 1 at hw
  change -log (D.saved (a.anchor R-1) (D.last (part x 1 (a.anchor R)))) +
    D.tax (part x 1 (a.anchor R)) - p.score (a.anchor R-1) ≤ _
  rw [s.plan.score_eq]
  linarith

end LinearCycles.Pieces
end
