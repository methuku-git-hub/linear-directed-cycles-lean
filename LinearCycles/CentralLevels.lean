module

public import LinearCycles.PieceGap

/-! A turn measures progress in just one constituent of terminal length N. Its retained interval has at least N/2 letters, so N/4 levels leave a margin at either end. -/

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

def level (o : b.words) (m : ℕ) := min (s.size/4) (m-(o.1.val+1+s.size/10))

theorem level_bound (o : b.words) (m : ℕ) : b.level o m ≤ s.size/4 := min_le_left _ _

theorem level_span (o : b.words) {m n : ℕ} (h : n ≤ m + s.p.cutoff) :
    b.level o n ≤ b.level o m + s.p.cutoff := by
  unfold level
  omega

theorem cut_half (o : b.words) (j : s.lastCut b.idx) :
    b.R ≤ 2*(b.R-j.val-(o.1.val+1)) :=
  ((s.live b.idx).long_cut (s.dimensions (s.live b.idx)).short j (Nat.le_of_lt_succ o.1.isLt)).2.2

theorem entry_index (o : b.words) : (b.entryPlace o).1 = o.1.val+1 := rfl
theorem exit_index (j : s.lastCut b.idx) : (b.exitPlace j).1 = b.R-j.val-1 := rfl

variable (j : s.lastCut b.idx) (he : b.R = s.size) (hn : 10000*s.p.cutoff ≤ s.size)
    (ho : b.sites.law.mass o ≠ 0)
include he hn ho

theorem full_gap : s.far b.entry (b.exit j) := by
  have hw := b.cut_half o j
  have hg : 6 ≤ s.p.cutoff := s.longest.plan.bounds.geo
  rw [← b.entry_at ho,← b.exit_at j ho]
  apply b.geometry_far ho <;> simp only [entry_index,exit_index] <;> omega

omit he in
theorem level_front (hr : a.1 < b.R) (hm : 0 < b.level o a.1) :
    s.far b.entry (coreMap ht e b.frame o a) := by
  rw [← b.entry_at ho]
  unfold level at hm
  refine b.geometry_far ho ?_ hr ?_ ?_ <;> simp only [entry_index] <;> omega

theorem level_back (hm : b.level o a.1 < s.size/4) :
    s.far (coreMap ht e b.frame o a) (b.exit j) := by
  rw [← b.exit_at j ho]
  have hw := b.cut_half o j
  have hg : 6 ≤ s.p.cutoff := s.longest.plan.bounds.geo
  unfold level at hm
  apply b.geometry_far ho <;> simp only [exit_index] <;> omega

end Core
end Selection

end LinearCycles.Pieces
end
