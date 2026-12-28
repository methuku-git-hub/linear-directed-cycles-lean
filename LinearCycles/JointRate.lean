module

public import LinearCycles.DistanceRate
public import LinearCycles.DistantSlot

/-! A quantitative bound with simultaneous decay in the gap and the distance. We use an inequality on the path weight so disconnected metric components require no convention for infinity. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.expansion_upper (hm : 1 ≤ m) (hl : m ≤ l) :
    expansion p l m ≤ 2*exp (3*(m:ℝ)) := by
  have hh := score_diff s.plan.wide.upper (Nat.sub_le l m)
  rw [show l-(l-m) = m by omega] at hh
  unfold expansion
  rw [s.plan.score_eq]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  linarith [curved_le hm,curved_nn m]

theorem Selected.joint_rate (hl : 2*k+1 ≤ l) {f d : ℝ}
    (ht' : 0 ≤ t) (hs : d ≤ exp (-t))
    (hg : f ≤ 4*exp (-p.score k))
    (hf : f ≤ exp ((k+1:ℕ):ℝ) * (metricFactor p (k+1) * d)) :
    expansion p l (k+1) * f ≤ distanceRate p k t := by
  rcases le_total t (14*((k:ℝ)+1)) with hh | hh
  · exact (mul_le_mul_of_nonneg_left hg (expand_pos _ _ _).le).trans
      ((s.slot_rate hl).trans (near_rate _ ht' hh))
  refine le_trans ?_ (far_rate _ hh)
  have hu : 0 ≤ metricFactor p (k+1) := by unfold metricFactor; positivity
  have he := hf.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs hu) (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left he (expand_pos p l (k+1)).le).trans ?_
  refine (mul_le_mul_of_nonneg_right (s.expansion_upper (Nat.succ_pos k)
    (by omega : k+1 ≤ l)) (mul_nonneg (exp_pos _).le (mul_nonneg hu (exp_pos _).le))).trans_eq ?_
  unfold metricFactor hitFactor
  simp only [Nat.cast_succ]
  rw [show 7*((k:ℝ)+1)-t = 3*((k:ℝ)+1)+((k:ℝ)+1)+3*((k:ℝ)+1)+ -t by ring,
    exp_add _ (-t),exp_add _ (3*((k:ℝ)+1)),exp_add (3*((k:ℝ)+1))]
  ring

end LinearCycles.Pieces
end
