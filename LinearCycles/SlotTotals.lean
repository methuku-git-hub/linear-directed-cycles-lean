module

public import LinearCycles.FreeSide
public import LinearCycles.CoreOverlap

/-! An additive slot statistic on an entire word, with its multiplicative exponential. Both orientations give the same statistic. -/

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

def slotTotal (ht : VertexTransitive X) (e : V) (p : Plan) (f : V → ℝ)
    (g : Aut X) (x : List (Letters X p)) :=
  ∑ i ∈ Finset.range x.length, ∑ a : Fin (p.radius+3), f (recording ht e p g x i a)

def wordExp (ht : VertexTransitive X) (e : V) (p : Plan) (f : V → ℝ) (t : ℝ) : WordTest X p :=
  fun g x => exp (t * slotTotal ht e p f g x)

omit [Fintype V] in
theorem slotTotal_read (ht : VertexTransitive X) (e : V) (f : V → ℝ) (dir : Bool)
    (g : Aut X) (x : List (Letters X p)) :
    slotTotal ht e p f g x = Encounters.total (readHits ht e f dir g x) x.length := by
  unfold Encounters.total
  cases dir
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [readHits,readIndex,Bool.false_eq_true,ite_false,show x.length-(x.length-1-i+1) = i by omega]
    rfl
  simp only [slotTotal,recording,readHits,readIndex,ite_true,Nat.add_sub_cancel]

omit [Fintype V] in
theorem wordExp_covariant (ht : VertexTransitive X) (e : V) (p : Plan) (f : V → ℝ) (t : ℝ) :
    Covariant ht e (wordExp ht e p f t) := by
  intro g x
  simp only [wordExp,slotTotal,aligned_length,recording,aligned_visit]

omit [Fintype V] in
theorem slotTotal_add (ht : VertexTransitive X) (e : V) (f : V → ℝ) (g : Aut X)
    (x y : List (Letters X p)) :
    slotTotal ht e p f g (x++y) =
      slotTotal ht e p f g x + slotTotal ht e p f (g * frame ht e x) y := by
  unfold slotTotal recording
  rw [List.length_append,sum_range_add]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => sum_congr rfl fun _ _ => by rw [earlier_visit _ _ (mem_range.mp hi)]
  exact sum_congr rfl fun i hi => sum_congr rfl fun _ _ => by rw [later_visit _ _ x (mem_range.mp hi),mul_smul]

omit [Fintype V] in
theorem wordExp_mul (ht : VertexTransitive X) (e : V) (f : V → ℝ) (t : ℝ) (g : Aut X)
    (x y : List (Letters X p)) :
    wordExp ht e p f t g (x++y) =
      wordExp ht e p f t g x * wordExp ht e p f t (g * frame ht e x) y := by
  rw [wordExp,slotTotal_add,mul_add,exp_add]
  rfl

omit [Fintype V] in
theorem full_slots (ht : VertexTransitive X) (e : V) (f : V → ℝ) (g : Aut X)
    (hx : x.length = N) :
    ∑ a ∈ coreSlots p N 0 0, f (slotMap ht e p g x a) = slotTotal ht e p f g x := by
  rw [coreSlots,sum_product,Nat.sub_zero,Nat.Ico_zero_eq_range,slotTotal,hx]
  rfl

theorem freePay_add (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (dir : Bool)
    (N : ℕ) (v : V) (P Q : WordTest X p) :
    freePay ht e p w dir N v (fun g x => P g x + Q g x) =
      freePay ht e p w dir N v P + freePay ht e p w dir N v Q := by
  cases dir <;> simp only [freePay,readPay,reversePay,forwardPay,endsAt,Bool.false_eq_true,
    ite_true,ite_false,one_mul,add_mul,kept_plus,sum_add_distrib]

theorem freePay_scale (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (dir : Bool)
    (N : ℕ) (v : V) (t : ℝ) (P : WordTest X p) :
    freePay ht e p w dir N v (fun g x => t * P g x) = t * freePay ht e p w dir N v P := by
  cases dir <;> simp only [freePay,readPay,reversePay,forwardPay,endsAt,Bool.false_eq_true,
    ite_true,ite_false,one_mul,mul_assoc t,kept_scale,Finset.mul_sum]

end LinearCycles.Pieces
end
