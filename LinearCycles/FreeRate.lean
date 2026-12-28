module

public import LinearCycles.FreeEntry
public import LinearCycles.EdgeSum

/-! Two bounds for the price of a free encounter. For small distances use the atom estimate, for large distances use comparison with the unconditioned walk. -/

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
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}

def freeRate (α : ℝ) := α/2000

theorem freeRate_pos (ha : 0 < α) : 0 < freeRate α := by unfold freeRate; positivity

theorem free_price (p : Plan) (ha : 0 < α) (ha' : α ≤ 1) {d : ℝ}
    (hd : d ≤ exp (-(i:ℝ))) (hg : t ≤ 2*exp (-(α*k)/100))
    (hf : t ≤ exp ((k+1:ℕ):ℝ) * (metricFactor p (k+1) * d)) :
    2*t ≤ pointCost p.radius * decay (freeRate α) (k+1) * decay (freeRate α) i := by
  have hx : curved (k+1) ≤ (k:ℝ)+1 := by simpa using curved_le (Nat.succ_pos k)
  have hy : curved i ≤ i := by
    rcases Nat.eq_zero_or_pos i with h|h
    · simp [h,curved,Real.zero_rpow (by norm_num : (9:ℝ)/10 ≠ 0)]
    exact curved_le h
  have hp : 0 ≤ hitFactor p := (by norm_num : (0:ℝ) ≤ 8).trans (factor_large p)
  unfold decay freeRate
  rw [show pointCost p.radius = hitFactor p * exp 5 from rfl,
    mul_assoc (hitFactor p),mul_assoc (hitFactor p),← exp_add,← exp_add]
  have ht := mul_le_mul_of_nonneg_left (add_le_add hx hy) ha.le
  rcases le_total (i:ℝ) (10*((k:ℝ)+1)) with h|h
  · have hh : 2*t ≤ 4*exp (-(α*k)/100) := by linarith
    refine hh.trans (mul_le_mul (by linarith [factor_large p]) (exp_le_exp.mpr ?_)
      (exp_pos _).le hp)
    linarith only [ht,mul_le_mul_of_nonneg_left h ha.le,ha',
      mul_nonneg ha.le (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hu : 0 ≤ metricFactor p (k+1) := by unfold metricFactor; positivity
  have he := hf.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd hu) (exp_pos _).le)
  refine le_trans (b := hitFactor p * exp (4*((k:ℝ)+1)-(i:ℝ))) ?_
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp)
  · refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold metricFactor hitFactor
    simp only [Nat.cast_succ]
    rw [show 4*((k:ℝ)+1)-(i:ℝ) = ((k:ℝ)+1) + (3*((k:ℝ)+1)) + -(i:ℝ) by ring,
      exp_add _ (-(i:ℝ)),exp_add _ (3*((k:ℝ)+1))]
    ring
  linarith only [ht,h,mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ (k:ℝ)+1+i) ha',
    Nat.cast_nonneg (α := ℝ) k]

theorem Selected.free_raw (s : Selected ht e p α ε H C u L b₀ w R)
    (hm : m < R) (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p w
    D.keptAvg m F ≤ exp m * avg D.law m F := by
  let D := model ht e p w
  have hc := D.retention s.advance.1 s.plan.bounds.eps s.plan.bounds.small (s.ready s.valid).one hm
  have hn : exp (-(m:ℝ)) ≤ D.sigma m :=
    (exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by linarith [s.plan.bounds.small] : 2*ε ≤ 1)))).trans hc
  have hp := (s.advance.1 _ hm).1
  apply (div_le_iff₀ hp).mpr
  have he : 0 ≤ avg D.law m F := avg_nonneg _ fun _ _ => hf _
  refine le_trans (b := avg D.law m F) (avg_mono _ fun x _ =>
    mul_le_of_le_one_left (hf x) (weight_mem D.test_unit _).2) ?_
  have hh := mul_le_mul_of_nonneg_left hn (mul_nonneg (exp_pos (m:ℝ)).le he)
  rw [exp_neg,mul_comm (exp _) _,mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',mul_one] at hh
  rw [mul_comm (avg _ _ _) (exp _)] at hh
  exact hh

end LinearCycles.Pieces
end
