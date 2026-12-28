module

public import LinearCycles.CutBudget
public import LinearCycles.TrialKernel

/-! Smoothing for actual cut kernels at every fixed final cut, under entirely numerical window bounds. -/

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
open Info
variable {k m t : ℕ}
open Tests
variable {f : ℕ → Observation V → ℝ}

variable (s : Selected ht e p α ε H C u L b w R) (h : SmoothWindow a α ε C R t)
include s h

theorem Selected.smooth (j : Fin (a.right+1)) :
    average X w (cutAt ht e p R a w j) ≤ 1/10^6 := by
  let : Nonempty V := ⟨e⟩
  let M := beforeStep ht e p R a w j.val
  let D := afterStep ht e p R a w j.val
  let N := a.left+1-t
  have hf := h.fits
  unfold Window.fits at hf
  have hn : N+t = a.left+1 := by unfold N; have := h.steps; omega
  have hi (i : ℕ) (hu : i < N) : i+1+t ≤ a.anchor R := by
    unfold Window.anchor
    omega
  have hj : a.anchor R ≤ R-j.val := by unfold Window.anchor; omega
  obtain ⟨h₃,h₄,h₆⟩ := s.cut_budget h
  refine test_smooth (baseLaw ht e p R w) (energy ht e p R a w)
    (fun r => located X (leftVertex ht e p R r)) (fun r => located X (lazyVertex ht e p R r))
    (located X (vertex ht e p R (R-j.val))) ht s.valid a.pos a.up hn h.pos
    (cut_stochastic ht e p R a w j).inv (cut_observation ht e p R a w j)
    (M := M) (D := D) (fun _ _ => stationary_st ht _ _ _) (fun _ _ => stationary_st ht _ _ _)
    (fun i hu => s.forward_moment h.pos (hi i hu) hj)
    (fun i hu => s.reverse_moment h.pos ((hi i hu).trans hj))
    (fun i hu k hk => s.snapshot a j.val (by omega))
    (cost_nonneg s.pos s.plan.bounds.alpha.le s.plan.bounds.eps)
    h₃ h₄ (net a (ratioLimit R C)) (jump_pos a C s.pos).le (s.cut_error h) h₆ h.shift

end LinearCycles.Pieces
end
