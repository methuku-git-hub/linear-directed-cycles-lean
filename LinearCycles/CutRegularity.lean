module

public import LinearCycles.TrimmedWalk

/-! Proper anchor segments give continuity of the cut kernel on the
support of the stopping mass and a directed bound on its span. -/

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

theorem Window.bounds (h : a.fits R) (hi : i ≤ a.left) :
    i+1 ≤ a.anchor R ∧ a.anchor R ≤ R ∧ a.anchor R-(i+1) < R ∧ 2 ≤ a.anchor R-(i+1) := by
  unfold Window.fits at h
  unfold Window.anchor
  omega

variable (s : Selected ht e p α ε H C u L b w R) (h : a.fits R)
include s h

theorem Selected.floor_level (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0)
    (hi : i ≤ a.left) : -log 2 ≤ level ht e p R a w z i := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Window.bounds h hi
  exact s.score_floor hz h₁ h₂ h₃ h₄

theorem Selected.continuous_level (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0)
    (hi : i ≤ a.left) :
    ContinuousWithinAt (fun q => scores (level ht e p R a q) a.incline z i) (domain (Edge X)) w := by
  obtain ⟨h₁,h₂,h₃,_⟩ := Window.bounds h hi
  exact (s.continuous_score hz h₁ h₂ h₃).add continuousWithinAt_const

theorem Selected.continuous_cut (j : Fin (a.right+1)) (v y : V) :
    ContinuousWithinAt (fun q => cutAt ht e p R a q j v y) (domain (Edge X)) w :=
  cut_at (leftVertex ht e p R) (vertex ht e p R (R-j.val)) a.left a.depth
    (P := fun q => (model ht e p q).terminalLaw R)
    (Y := fun q => scores (level ht e p R a q) a.incline)
    a.pos s.terminal_cont (fun _ hz _ hi => s.continuous_level h hz hi) X v y

theorem Selected.continuous_trimmed (v y : V) :
    ContinuousWithinAt (fun q => trimmed ht e p R a q v y) (domain (Edge X)) w := by
  unfold trimmed blend
  apply continuousWithinAt_finsetSum
  exact fun j _ => continuousWithinAt_const.mul (s.continuous_cut h j v y)

theorem Selected.cut_span (j : Fin (a.right+1)) :
    Span X (walkRange p R) (cutAt ht e p R a w j) := by
  intro v y hv
  unfold cutAt at hv
  obtain ⟨g,z,i,hz,hi,rfl,rfl⟩ := cut_support _ _ _ _ _ _ hv
  have hr := ((model ht e p w).terminal_raw s.pos s.removed hz).1
  have hs : Supported ht e p.radius p.tags w (List.ofFn z) := raw_support hr
  have hu := (Window.bounds h hi).1
  unfold Window.anchor at hu
  have he := position_range (i := i+1) (j := R-j.val) s.valid hs (by omega) (by simp) g
  exact he.mono (Nat.mul_le_mul_right _ (by omega))

theorem Selected.trimmed_span :
    Span X (walkRange p R) (trimmed ht e p R a w) :=
  blend_span _ (fun j => s.cut_span h j)

end LinearCycles.Pieces
end
