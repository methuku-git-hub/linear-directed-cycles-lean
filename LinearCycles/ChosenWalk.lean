module

public import LinearCycles.SmoothWalk

/-! The concrete product of the retained mixture, the longest retained cut law and the independent tail. -/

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
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}

def mixture (ht : VertexTransitive X) (e : V) (p : Plan) (u B : ℕ) (w : Edge X → ℝ) :=
  cutFamily u (family ht e p (cutWindow B)) w

def actual (ht : VertexTransitive X) (e : V) (p : Plan) (C B : ℕ) (w : Edge X → ℝ)
    (idx : Candidate V u) :=
  productLaw len (lengthMass ht e p C u w) (mixture ht e p u B w) idx
    (tailKernel ht e p w (tailLength B (len idx)))

variable (h : Trial ht e p α ε H C u L b) (g : UniformScale α ε C B u)
include h g

theorem Trial.choose :
    ∃ w ∈ domain (Edge X), ∃ idx : Candidate V u,
      Chosen X len (lengthMass ht e p C u w) (mixture ht e p u B w) idx := by
  let := h.edge
  refine h.common (F := family ht e p (cutWindow B)) (fun _ _ _ => trimmed_stochastic _ _ _ _ _ _)
    (fun _ _ s => s.continuous_trimmed (g.dimensions _ s.live.1).smooth.fits) ?_
  exact fun _ _ s => smooth_average s.valid (s.smooth (g.dimensions _ s.live.1).smooth)

theorem Trial.chosen_walk (hw : w ∈ domain (Edge X)) {idx : Candidate V u}
    (hc : Chosen X len (lengthMass ht e p C u w) (mixture ht e p u B w) idx) :
    SmoothWalk X e (len idx) (actual ht e p C B w idx) := by
  have s := h.retained hw hc.selected
  have hd := g.dimensions _ s.live.1
  refine smooth_product s hc (s.tail_st hd.tail) (s.tail_span hd.tail) ?_ ?_
  · intro i hi v y hy
    have si := h.retained hw hi
    exact (si.trimmed_span (g.dimensions _ si.live.1).smooth.fits v y hy).mono
      (Nat.mul_le_mul_right _ (hc.last _ hi))
  intro v y
  have hx := price_exponential (γ := 1/2) s.pos le_rfl
    (g.atom _ (h.plan.wide.linear.2.trans s.scale.1))
  rw [target,← sqrt_eq_rpow] at hx
  exact (s.trimmed_atom hd.short v y).trans hx

theorem Trial.smooth_walk : ∃ R K, u^40 ≤ 4*R ∧ SmoothWalk X e R K := by
  obtain ⟨w,hw,idx,hc⟩ := h.choose g
  exact ⟨_,_,(h.retained hw hc.selected).scale.1,h.chosen_walk g hw hc⟩

end LinearCycles.Pieces
end
