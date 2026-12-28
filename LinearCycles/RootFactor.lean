module

public import LinearCycles.StationaryCut
public import LinearCycles.FreeMarks

/-! Split a nonnegative test at a single prescribed witness. Both sides may be empty. The witness piece itself pays only a single-slot transition. -/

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
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}
variable {offset : I → ℕ} {a₄ : I}
variable {qL qR : ℝ}

def rootedAt (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : WordTest X p) (v : V) (i : ℕ) (a : Fin (p.radius+3)) : WordTest X p :=
  fun g x => U g x * atVertex v (recording ht e p g x i a)

structure RootFactor (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (i j : ℕ) (U P Q : WordTest X p) (qL qR : ℝ) : Prop where
  nn : ∀ g x, 0 ≤ U g x
  nnL : ∀ g x, 0 ≤ P g x
  factor : ∀ g x y z, x.length = i → y.length = 1 → z.length = j →
    U g (x++y++z) = P g x * Q (g * frame ht e (x++y)) z
  covL : Covariant ht e P
  covR : Covariant ht e Q
  left : ∀ b, freePay ht e p w false i b P ≤ qL
  right : ∀ b, freePay ht e p w true j b Q ≤ qR
  nonneg : 0 ≤ qR

variable (h : RootFactor ht e p w i j U P Q qL qR)
include h

theorem RootFactor.forward (g : Aut X) :
    (model ht e p w).keptAvg j (Q g) ≤ qR := by
  have hh := (aligned_cost w (unit_charge ht e p) h.covR j g).trans_le (h.right (g • e))
  simpa only [forwardPay,one_mul] using hh

theorem RootFactor.piece (v : V) (a : Fin (p.radius+3)) (g : Aut X)
    (hx : x.length = i) (hy : y.length = 1) (hz : z.length = j) :
    rootedAt ht e p U v i a g (x++y++z) =
      P g x * atVertex v ((g * frame ht e x) • initial e p.radius a.val y) *
      Q (g * frame ht e (x++y)) z := by
  rw [rootedAt,h.factor g x y z hx hy hz,recording,
    earlier_visit ht e (by rw [List.length_append]; omega : i < (x++y).length)]
  have he := later_visit ht e x (by omega : 0 < y.length) a.val
  rw [Nat.add_zero,hx,first_visit] at he
  rw [he,mul_smul,mul_right_comm]

theorem RootFactor.integrate (v : V) (a : Fin (p.radius+3)) (g : Aut X) (hx : x.length = i) :
    let D := model ht e p w
    D.keptAvg 1 (fun y => D.keptAvg j fun z => rootedAt ht e p U v i a g (x++y++z)) ≤
      qR * (P g x * oneSlot ht e p w a (g • endpoint ht e x) v) := by
  let D := model ht e p w
  let G := g * frame ht e x
  have he := oneSlot_first ht e p w a G v
  rw [show G • e = g • endpoint ht e x from mul_smul _ _ _] at he
  rw [← he,← D.kept_scale,← D.kept_scale]
  refine D.kept_mono fun y hy => ?_
  let A := atVertex v (G • initial e p.radius a.val y)
  have hu : 0 ≤ A := (atVertex_unit _ _).1
  have hh := mul_le_mul_of_nonneg_left (h.forward (g * frame ht e (x++y)))
    (mul_nonneg (h.nnL g x) hu)
  rw [← D.kept_scale,mul_comm _ qR] at hh
  refine le_trans (le_of_eq (D.kept_congr ?_)) hh
  intro z hz
  exact h.piece v a g hx hy hz

theorem RootFactor.three (v : V) (a : Fin (p.radius+3)) (g : Aut X) :
    let D := model ht e p w
    D.keptAvg i (fun x => D.keptAvg 1 (fun y => D.keptAvg j fun z =>
      rootedAt ht e p U v i a g (x++y++z))) ≤
      qR * ∑ b, forwardPay ht e w (fun _ => 1) i g (endsAt ht e b P) *
        oneSlot ht e p w a b v := by
  let D := model ht e p w
  rw [← pay_endpoint ht e w (fun _ => 1) i g P
    (fun b => oneSlot ht e p w a b v),← D.kept_scale]
  refine D.kept_mono fun x hx => ?_
  rw [one_mul]
  exact h.integrate v a g hx

end LinearCycles.Pieces
end
