module

public import LinearCycles.CutPrice
public import LinearCycles.SegmentAtom

/-! Conditioning and averaging over both cuts cost at most one extra
power of R for the largest transition probability. -/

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

def Window.short (a : Window) (R : ℕ) := 2*(a.left+a.right+2) ≤ R

theorem Window.fits_short (h : a.short R) : a.fits R := by
  unfold Window.short at h
  unfold Window.fits
  omega

variable (s : Selected ht e p α ε H C u L b w R) (h : a.short R)
include s h

theorem Selected.long_cut (j : Fin (a.right+1)) (hi : i ≤ a.left) :
    i+1 < R-j.val ∧ Long α (R-j.val-(i+1)) ∧ R ≤ 2*(R-j.val-(i+1)) := by
  have hu := s.plan.min
  have hl := s.live.1
  unfold Window.short at h
  exact ⟨by omega,s.plan.bounds.long _ (by omega),by omega⟩

theorem Selected.cut_atom (j : Fin (a.right+1)) (v y : V) :
    cutAt ht e p R a w j v y ≤ (R:ℝ)*(8*(R:ℝ)^C*exp (-(α*R)/200)) := by
  have he : ((a.left+1:ℕ):ℝ) ≤ R := by
    unfold Window.short at h
    exact_mod_cast (show a.left+1 ≤ R by omega)
  unfold cutAt
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  apply cut_le _ _ _ _ a.pos
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := s.long_cut h j hi
  refine (s.segment_atom (Nat.succ_pos i) h₁ (Nat.sub_le _ _) h₂ v y).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hv : (R:ℝ) ≤ 2*((R-j.val-(i+1):ℕ):ℝ) := by exact_mod_cast h₃
  linarith [mul_le_mul_of_nonneg_left hv s.plan.bounds.alpha.le]

theorem Selected.trimmed_atom (v y : V) :
    trimmed ht e p R a w v y ≤ 8*(R:ℝ)^(C+1)*exp (-(α*R)/200) := by
  let f := Tests.flat (Fin (a.right+1))
  unfold trimmed blend
  refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (s.cut_atom h j v y) (f.nonneg _))).trans ?_
  rw [← Finset.sum_mul,f.norm,one_mul,pow_succ]
  exact le_of_eq (by ring)

end LinearCycles.Pieces
end
