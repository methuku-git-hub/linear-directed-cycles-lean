module

public import LinearCycles.WitnessControl

/-! Isolate the piece containing a specified slot. Integrate first the free suffix and then this one piece. The remaining factor is its single-slot kernel. -/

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

def witnessTest (ht : VertexTransitive X) (e : V) (p : Plan) (f : V → ℝ)
    (t : ℝ) (v : V) (i : ℕ) (a : Fin (p.radius+3)) : WordTest X p :=
  fun g x => wordExp ht e p f t g x * atVertex v (recording ht e p g x i a)

omit [Fintype V] in
theorem witness_nn (ht : VertexTransitive X) (e : V) (p : Plan) (f : V → ℝ)
    (t : ℝ) (v : V) (i : ℕ) (a : Fin (p.radius+3)) (g : Aut X) (x : List (Letters X p)) :
    0 ≤ witnessTest ht e p f t v i a g x := mul_nonneg (exp_pos _).le (atVertex_unit _ _).1

omit [Fintype V] in
theorem witness_piece (ht : VertexTransitive X) (e : V) (f : V → ℝ)
    (t : ℝ) (v : V) (a : Fin (p.radius+3)) (g : Aut X)
    (hx : x.length = i) (hy : y.length = 1) (z : List (Letters X p)) :
    witnessTest ht e p f t v i a g (x++y++z) =
      wordExp ht e p f t g x * (wordExp ht e p f t (g * frame ht e x) y *
        atVertex v ((g * frame ht e x) • initial e p.radius a.val y)) *
      wordExp ht e p f t (g * frame ht e (x++y)) z := by
  rw [witnessTest,wordExp_mul,wordExp_mul,recording,
    earlier_visit ht e (by rw [List.length_append]; omega : i < (x++y).length)]
  have he := later_visit ht e x (by omega : 0 < y.length) a.val
  rw [Nat.add_zero,hx,first_visit] at he
  rw [he,mul_smul]
  ring

variable (h : WitnessControl ht e p w R f t) (hj : j < R)
include h hj

theorem WitnessControl.integrate (v : V) (a : Fin (p.radius+3)) (g : Aut X) (hx : x.length = i) :
    let D := model ht e p w
    D.keptAvg 1 (fun y => D.keptAvg j fun z => witnessTest ht e p f t v i a g (x++y++z)) ≤
      36 * (wordExp ht e p f t g x * oneSlot ht e p w a (g • endpoint ht e x) v) := by
  let D := model ht e p w
  let G := g * frame ht e x
  let E := wordExp ht e p f t
  have he := oneSlot_first ht e p w a G v
  rw [show G • e = g • endpoint ht e x from mul_smul _ _ _] at he
  rw [← he,← D.kept_scale,← D.kept_scale]
  refine D.kept_mono fun y hy => ?_
  let A := atVertex v (G • initial e p.radius a.val y)
  have hu : 0 ≤ A := (atVertex_unit _ _).1
  have hp : 0 ≤ E g x := (exp_pos _).le
  have hp' : 0 ≤ E G y := (exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left (h.forward hj (g * frame ht e (x++y)))
    (mul_nonneg hp (mul_nonneg hp' hu))
  rw [← D.kept_scale] at hh
  have hm : E G y ≤ 3 := h.single G y hy
  refine le_trans (le_of_eq (D.kept_congr ?_)) (hh.trans ?_)
  · intro z _
    exact witness_piece ht e f t v a g hx hy z
  change E g x * (E G y * A) * 12 ≤ 36 * (E g x * A)
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hp hu)]

theorem WitnessControl.three (v : V) (a : Fin (p.radius+3)) (g : Aut X) (i : ℕ) :
    let D := model ht e p w
    D.keptAvg i (fun x => D.keptAvg 1 (fun y => D.keptAvg j fun z =>
      witnessTest ht e p f t v i a g (x++y++z))) ≤
      36 * ∑ b, forwardPay ht e w (fun _ => 1) i g (endsAt ht e b (wordExp ht e p f t)) *
        oneSlot ht e p w a b v := by
  let D := model ht e p w
  rw [← pay_endpoint ht e w (fun _ => 1) i g (wordExp ht e p f t)
    (fun b => oneSlot ht e p w a b v),← D.kept_scale]
  refine D.kept_mono fun x hx => ?_
  rw [one_mul]
  exact h.integrate hj v a g hx

end LinearCycles.Pieces
end
