module

public import LinearCycles.WitnessPiece
public import LinearCycles.SelectedSplit
public import LinearCycles.RawMoments

/-! Averaging over the uniform automorphism recovers the factor inverse to the graph order. The starting vertex sum is a reverse free-end mean. -/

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

theorem mean_end (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (hp : Covariant ht e P) (i : ℕ) (b : V) :
    Fintype.card V * (flat (Aut X)).mean (fun g =>
      forwardPay ht e w (fun _ => 1) i g (endsAt ht e b P)) =
      freePay ht e p w false i b P := by
  let H := fun v => forwardPay ht e w (fun _ => 1) i (shift ht e v) (endsAt ht e b P)
  refine Eq.trans ?_ (flat_sum ht e H)
  exact congrArg ((Fintype.card V:ℝ) * ·) ((flat (Aut X)).congr fun g _ =>
    aligned_cost w (unit_charge ht e p) (hp.ends b) i g)

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : WitnessControl ht e p w R f t)
include s h

theorem WitnessControl.average (hi : i < R) (v : V) (a : Fin (p.radius+3)) :
    Fintype.card V * (flat (Aut X)).mean (fun g => ∑ b,
      forwardPay ht e w (fun _ => 1) i g (endsAt ht e b (wordExp ht e p f t)) *
        oneSlot ht e p w a b v) ≤ 12 := by
  rw [Law.sum,Finset.mul_sum]
  simp only [Law.scale_right,← mul_assoc,mean_end ht e w (wordExp_covariant ht e p f t)]
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (h.sides i hi false b)
    (oneSlot_nn ht e p w a b v)).trans ?_
  rw [← Finset.mul_sum,s.slot_col,mul_one]

theorem WitnessControl.stationary (hi : 0 < i) (hi' : i < R) (v : V) (a : Fin (p.radius+3)) :
    Fintype.card V * (baseLaw ht e p R w).mean (fun z =>
      witnessTest ht e p f t v i a z.1 (List.ofFn z.2)) ≤ 3456*(R:ℝ)^C := by
  let j := R-(i+1)
  let D := model ht e p w
  let Y := fun g => ∑ b, forwardPay ht e w (fun _ => 1) i g (endsAt ht e b (wordExp ht e p f t)) *
    oneSlot ht e p w a b v
  have hh (g : Aut X) : (D.terminalLaw R).mean (fun z =>
      witnessTest ht e p f t v i a g (List.ofFn z)) ≤ 8*(R:ℝ)^C * (36 * Y g) :=
    (s.three_bound (by unfold j; omega : i+1+j = R) hi (by omega) (witness_nn ht e p f t v i a g)).trans
      (mul_le_mul_of_nonneg_left (h.three (show j < R by unfold j; omega) v a g i) (by positivity))
  rw [baseLaw,translate_mean]
  refine (mul_le_mul_of_nonneg_left ((flat (Aut X)).mono hh) (Nat.cast_nonneg _)).trans ?_
  rw [Law.scale,Law.scale]
  have he : Fintype.card V * (flat (Aut X)).mean Y ≤ 12 := h.average s hi' v a
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (R:ℝ)^C)]

end LinearCycles.Pieces
end
