module

public import LinearCycles.WitnessAverage
public import LinearCycles.CutPrice

/-! Pass to the tilted cut law. Counting all initial cut labels costs at most the terminal length. The unweighted probability at any specified slot stays exactly inverse to the order. -/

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
abbrev TransCut (X : Digraph V) (p : Plan) (R : ℕ) (c : Window) := Aut X × CutWord X p R c
def stationLaw (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (c : Window) (w : Edge X → ℝ) :=
  translated X (cutLaw ht e p R c w)
def stationSlots (ht : VertexTransitive X) (e : V) (o : TransCut X p R c) := coreMap ht e o.1 o.2

theorem translated_slot (ht : VertexTransitive X) (Q : Law T) (Y : T → V) (v : V) :
    Fintype.card V * (translated X Q).mean (fun z => atVertex v (z.1 • Y z.2)) = 1 := by
  rw [translate_mean,exchange (flat (Aut X)) Q (fun g z => atVertex v (g • Y z)),← Law.scale]
  refine (Q.congr (g := fun _ => 1) fun z _ => ?_).trans (Q.mean_const _)
  rw [flat_sum ht (Y z) (atVertex v),atVertex_sum]

theorem cut_slot (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ)
    (c : Window) (w : Edge X → ℝ) (a : Place p) (v : V) :
    Fintype.card V * (stationLaw ht e p R c w).mean (fun o => atVertex v (stationSlots ht e o a)) = 1 :=
  translated_slot ht (cutLaw ht e p R c w)
    (fun o => slotVisit ht e p a.1 a.2.val (List.ofFn o.2)) v

theorem cut_charge (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (hc : c.left < R) (F : Aut X → Word X p R → ℝ) (hf : ∀ g z, 0 ≤ F g z) :
    (stationLaw ht e p R c w).mean (fun o => F o.1 o.2.2) ≤
      R * (baseLaw ht e p R w).mean (fun z => F z.1 z.2) := by
  let Q := (model ht e p w).terminalLaw R
  let Y := scores (level ht e p R c w) c.incline
  rw [stationLaw,baseLaw,translate_mean,translate_mean,← Law.scale]
  apply Law.mono
  intro g
  have hh : ((c.left+1:ℕ):ℝ) ≤ R := by exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Q.ge_zero (hf g)))
  rw [Law.mean,Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (joint_le Q Y c.pos (i,z)) (hf g z)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Law.mean,Q]

def labeledExp (ht : VertexTransitive X) (e : V) (f : V → ℝ) (t : ℝ) (v : V)
    (a : Place p) (o : TransCut X p R c) :=
  witnessTest ht e p f t v a.1 a.2 o.1 (List.ofFn o.2.2)

theorem WitnessControl.tilted (s : Selected ht e p α ε H C u L b₀ w R)
    (h : WitnessControl ht e p w R f t) (hc : c.left < R) (v : V)
    (a : Place p) (ha : 0 < a.1) (ha' : a.1 < R) :
    Fintype.card V * (stationLaw ht e p R c w).mean (labeledExp ht e f t v a) ≤
      3456*(R:ℝ)^(C+1) := by
  have he := cut_charge ht e p w hc
    (fun g z => witnessTest ht e p f t v a.1 a.2 g (List.ofFn z))
    (fun g _ => witness_nn ht e p f t v _ _ g _)
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,pow_succ]
  exact (mul_le_mul_of_nonneg_left (h.stationary s ha ha' v a.2) (Nat.cast_nonneg _)).trans_eq (by ring)

end LinearCycles.Pieces
end
