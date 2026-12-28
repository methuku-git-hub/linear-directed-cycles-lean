module

public import LinearCycles.HalfMarks

/-! Simultaneously prescribe separated deep marks. Apply the two half bounds to the same event and multiply, allowing any dependence between halves. -/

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

theorem Apart.restrict (h : Apart U₀ pos D) (hu : Z₁ ⊆ U₀) : Apart Z₁ pos D :=
  fun a ha b hb => h a (hu ha) b (hu hb)

theorem class_nonneg {Ω : Type} [Fintype Ω] (Q : Law Ω) (S : Finset Ω)
    {f : Ω → ℝ} (hf : ∀ o ∈ S, 0 ≤ f o) : 0 ≤ classMean Q S f :=
  div_nonneg (sum_nonneg fun o ho => mul_nonneg (Q.nonneg _) (hf o ho))
    (sum_nonneg fun _ _ => Q.nonneg _)

theorem CoreClass.joint_marks (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (hf : FitsCore R c (i,j))
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (g : Aut X)
    (hd : 1 ≤ D) (hs : Apart U₀ pos D)
    (hp : ∀ a ∈ U₀, i+D ≤ pos a ∧ pos a+1+D ≤ R-j) :
    (classMean (cutLaw ht e p R c w) A (classMarks ht e U₀ pos slotNo label g))^2 ≤
      4 * (labelPrice p.radius α D)^U₀.card := by
  let P := cutLaw ht e p R c w
  let f := fun B => classMarks ht e B pos slotNo label g (R := R) (c := c)
  let B := U₀.filter fun a => 2*(pos a+1-i) ≤ R-(i+j)+1
  have hv (Z : Finset I) (hz : Z ⊆ U₀) (dir : Bool)
      (hh : ∀ a ∈ Z, 2 * fromEnd dir i (R-j) (pos a) ≤ R-(i+j)+1) :
      classMean P A (f U₀) ≤ 2*labelPrice p.radius α D ^ Z.card := by
    refine le_trans (b := classMean P A (f Z)) (class_mono fun _ _ =>
      markedAt_subset _ _ _ _ _ _ _ _ hz) (h.half_marks s hf slotNo label g dir hd (hs.restrict hz)
      (fun a ha => by have := hp a (hz ha); omega) (fun a ha => ⟨?_,hh a ha⟩))
    have := hp a (hz ha)
    unfold fromEnd
    split <;> omega
  have hu : B ⊆ U₀ := filter_subset _ _
  have hl := hv B hu true (fun a ha => (mem_filter.mp ha).2)
  have hr := hv (U₀ \ B) sdiff_subset false (fun a ha => by
    obtain ⟨hx,hy⟩ := mem_sdiff.mp ha
    have he : ¬ 2*(pos a+1-i) ≤ R-(i+j)+1 := fun h => hy (mem_filter.mpr ⟨hx,h⟩)
    have := hp a hx
    simp only [fromEnd,Bool.false_eq_true,ite_false]
    omega)
  have hn : 0 ≤ classMean P A (f U₀) :=
    class_nonneg _ _ fun _ _ => (markedAt_unit _ _ _ _ _ _ _ _ _).1
  rw [sq]
  refine (mul_le_mul hl hr hn (hn.trans hl)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,card_sdiff_of_subset hu,Nat.add_sub_of_le (card_le_card hu)]
  norm_num

end LinearCycles.Pieces
end
