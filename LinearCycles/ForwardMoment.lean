module

public import LinearCycles.ScorePrice
public import LinearCycles.ReverseMoment

/-! Transfer the forward product estimate to the stationary terminal law, allowing the change in score at the observation indices. -/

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

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.forward_moment (hp : 0 < t) (hi : i+1+t ≤ a.anchor R) (hj : a.anchor R ≤ R-j) :
    ForwardBound (baseLaw ht e p R w) (seen ht e p R j i) (lazyStep X w) t
      (fun z => energy ht e p R a w z i - energy ht e p R a w z (i+t))
      (Pieces.score α t + baseCost C R t ε) := by
  intro f hf
  let D := model ht e p w
  let k := a.anchor R-(i+1+t)
  let m := R-j-a.anchor R
  have hk : i+1+t+k = a.anchor R := by unfold k; omega
  have he : R-j-(i+1)=t+k+m := by unfold m; omega
  let G := fun x => Pieces.price ht e p w t k x * productMean ht e p f t x
  have hn := productMean_nn ht e p (f := f) (t := t) (fun u hu => (hf u hu).1)
  have hh := s.block_cost (by omega : 0 < i+1) (by omega : i+1 < R-j) (by omega)
    (G := G) (by positivity : 0 ≤ 4*exp (2*ε*t))
    (fun x => mul_nonneg (price_nn _ _ _ _ _ _ _) (hn x)) (by
      dsimp only
      rw [he]
      have hv := D.replace_middle s.advance.1 s.plan.bounds.eps s.plan.bounds.small
        (s.ready s.valid).one (by omega : t+k+m < R)
      exact (forward_block ht e p w s.valid hf (s.advance.1 (t+k) (by omega)).1 m).trans hv)
  let F := fun z => exp (-(level ht e p R a w z i - level ht e p R a w z (i+t)))
  refine (observed_mean ht e p w (hi.trans hj) F f).trans_le ?_
  rw [exp_add,exp_baseCost s.pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [← Law.scale]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : (D.terminalLaw R).mass z = 0
  · change (D.terminalLaw R).mass z * _ ≤ (D.terminalLaw R).mass z * _
    simp only [hz,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ?_ (Law.nonneg _ _)
  dsimp only [G]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.score_price hz hk hj) (hn _)

end LinearCycles.Pieces
end
