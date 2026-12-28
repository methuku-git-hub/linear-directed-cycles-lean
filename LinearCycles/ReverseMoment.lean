module

public import LinearCycles.ObservedMean
public import LinearCycles.IndependentPrice

/-! The reverse product estimate on the original stationary terminal law, uniformly for every eligible start and final cut. -/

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

def baseCost (C R t : ℕ) (ε : ℝ) := log 32 + C * log R + 2*ε*t

theorem exp_baseCost (h : 0 < R) :
    exp (baseCost C R t ε) = 8*(R:ℝ)^C*(4*exp (2*ε*t)) := by
  rw [baseCost,exp_add,exp_add,exp_nat_mul,exp_log (by norm_num),exp_log (by positivity)]
  ring

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.reverse_moment (hp : 0 < t) (hi : i+1+t ≤ R-j) :
    ReverseBound (baseLaw ht e p R w) (seen ht e p R j i) (lazyStep X w) t (baseCost C R t ε) := by
  intro f hf
  let D := model ht e p w
  let m := R-j-(i+1+t)
  have he : R-j-(i+1)=t+m := by unfold m; omega
  have hh := s.block_cost (by omega : 0 < i+1) (by omega : i+1 < R-j) (by omega)
    (G := productMean ht e p f t) (by positivity : 0 ≤ 4*exp (2*ε*t))
    (productMean_nn ht e p (fun k hk => (hf k hk).1)) (by
      dsimp only
      rw [he]
      have hv := D.replace_prefix s.advance.1 s.plan.bounds.eps s.plan.bounds.small
        (s.ready s.valid).one (by omega : t+m < R)
      exact (reverse_block ht e p w s.valid hf m).trans (hv.trans
        (mul_le_mul_of_nonneg_left (by linarith [exp_pos (2*ε*t)])
          (total_nonneg _ D.test_unit _))))
  have hx := observed_mean ht e p w hi (fun _ => 1) f
  simp only [one_mul] at hx
  rw [hx,exp_baseCost s.pos]
  exact hh

end LinearCycles.Pieces
end
