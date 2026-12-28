module

public import LinearCycles.StationaryCut

/-! Lower the exponential rate at a prescribed slot. Splitting at the square root of the terminal length removes the polynomial cost without a fractional power of the graph order. -/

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
open Tests
variable {a₁ : Place p} {z₀' : TransCut X p R c}

def stationRate (t : ℝ) (C : ℕ) := t / ((2*(C+2)+2:ℕ):ℝ)

theorem stationRate_pos (ht' : 0 < t) (C : ℕ) : 0 < stationRate t C := by
  unfold stationRate; positivity

theorem stationRate_le (ht' : 0 ≤ t) (C : ℕ) : stationRate t C ≤ t :=
  div_le_self ht' (by exact_mod_cast (show 1 ≤ 2*(C+2)+2 by omega))

theorem split_exponential (t x : ℝ) (C : ℕ) (hr : 1 ≤ R) :
    exp (stationRate t C * x) ≤ √(R:ℝ) + (1/(R:ℝ)^(C+2)) * exp (t*x) := by
  let y := exp (stationRate t C * x)
  have hp : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hy : 0 < y := exp_pos _
  rcases le_total y (√(R:ℝ)) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have he : (R:ℝ) ≤ y^2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ (R:ℝ))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hh : y ≤ y^2 := by nlinarith [hp.trans he]
  refine le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg R) he (C+2))
    (by positivity) (sq_nonneg _)).trans_eq ?_
  rw [mul_comm,← pow_mul,← pow_add]
  unfold y
  rw [← exp_nat_mul]
  congr 1
  unfold stationRate
  field_simp

theorem WitnessControl.small (s : Selected ht e p α ε H C u L b₀ w R)
    (h : WitnessControl ht e p w R f t) (hc : c.left < R)
    (v : V) (a : Place p) (ha : 0 < a.1) (ha' : a.1 < R) :
    Fintype.card V * (stationLaw ht e p R c w).mean
      (labeledExp ht e f (stationRate t C) v a) ≤ 2 * √(R:ℝ) := by
  let P := stationLaw ht e p R c w
  let Y := fun o : TransCut X p R c => atVertex v (stationSlots ht e o a)
  let Z := labeledExp ht e f t v a (R := R) (c := c)
  have hh (o : TransCut X p R c) : labeledExp ht e f (stationRate t C) v a o ≤
      √(R:ℝ) * Y o + (1/(R:ℝ)^(C+2)) * Z o := by
    have hu := mul_le_mul_of_nonneg_right (split_exponential t
      (slotTotal ht e p f o.1 (List.ofFn o.2.2)) C s.pos) (show 0 ≤ Y o from (atVertex_unit _ _).1)
    rw [add_mul,mul_assoc (1/_)] at hu
    exact hu
  refine (mul_le_mul_of_nonneg_left (P.mono hh) (Nat.cast_nonneg _)).trans ?_
  rw [Law.plus,Law.scale,Law.scale,mul_add,mul_left_comm (Fintype.card V:ℝ) (√_),
    show (Fintype.card V:ℝ) * P.mean Y = 1 from cut_slot ht e p R c w a v,
    mul_one,mul_left_comm (Fintype.card V:ℝ) (1/_),two_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (h.tilted s hc v a ha ha')
    (by positivity : 0 ≤ 1/(R:ℝ)^(C+2))).trans ?_)
  have hr : (3456:ℝ) ≤ R := by exact_mod_cast (by have := s.scale.2; omega : 3456 ≤ R)
  have hp : 0 < (R:ℝ) := by linarith
  refine le_trans ?_ (Real.one_le_sqrt.mpr (by linarith : (1:ℝ) ≤ R))
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity),one_mul,
    show C+2 = C+1+1 from rfl,pow_succ _ (C+1),mul_comm _ (R:ℝ)]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

end LinearCycles.Pieces
end
