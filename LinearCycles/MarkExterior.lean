module

public import LinearCycles.AbsoluteMarks

/-! Conditioning on an exterior class costs only the prescribed expansion at the farthest marked position on one side. -/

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

def classMarks (ht : VertexTransitive X) (e : V) (U : Finset I) (pos : I → ℕ)
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (g : Aut X) (o : CutWord X p R c) :=
  markedAt ht e p U pos slotNo label g (List.ofFn o.2)

theorem CoreClass.mark_mean (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (ho : o ∈ A)
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (dir : Bool)
    (hp : ∀ a ∈ U₀, i ≤ pos a ∧ pos a < R-j)
    (hl : 0 < m) (hr : i+j+m < R)
    (hm : ∀ a ∈ U₀, fromEnd dir i (R-j) (pos a) ≤ m) :
    classMean (cutLaw ht e p R c w) A (classMarks ht e U₀ pos slotNo label 1) ≤
      2 * markedPay ht e w (taxWeight ht e w) dir (coreScale p (R-(i+j))) U₀
        (fun a => fromEnd dir i (R-j) (pos a)) slotNo label (boundaryVertex ht e i j dir o) m := by
  rw [markedPay,← mul_assoc,show 2 * coreScale p (R-(i+j)) m = expansion p (R-(i+j)) m from rfl]
  cases dir
  · let H := markTest ht e p U₀ (fun a => fromEnd false i (R-j) (pos a)) slotNo label false
    have hg (a : V) (x) : 0 ≤ H (shift ht e a) x := marks_nn _ _ _ _ _ _ _ _ _ _
    have hf (a : V) : FreeTag (H (shift ht e a)) := marks_free _ _ _ _ _ _ _ _ _
    have hh := h.right_mean s hl hr ho hg hf
    dsimp only at hh
    rw [right_pay_eq ht e p w m _ H] at hh
    refine le_trans (le_of_eq (class_congr ?_)) hh
    intro z _
    let x := List.ofFn z.2
    let b := R-(j+m)
    have hb : rightBase ht e j m z = frame ht e (x.take b) • e := by
      simp only [rightBase,cutExterior,exterior,outsideData,List.length_ofFn,cut_prefix _ (Nat.zero_le _)]
      rfl
    have ha : addRight ht e j m z = readFrom ht e (frame ht e (x.take b)) (part x b (R-j)) := by
      rw [addRight,readRight,List.length_ofFn]
    have hx (a) (ha : a ∈ U₀) : b ≤ pos a ∧ pos a < R-j := by
      have := hm a ha
      simp only [fromEnd,Bool.false_eq_true,ite_false] at this
      unfold b; have := hp a ha; omega
    rw [hb,ha,show Covariant ht e H from marks_covariant _ _ _ _ _ _ _ _]
    rw [classMarks,markedAt_part ht e slotNo label 1 hx false (by rw [List.length_ofFn]; omega),one_mul]
    rfl
  let g := frame ht e ((List.ofFn o.2).take i)
  let H := markTest ht e p U₀ (fun a => fromEnd true i (R-j) (pos a)) slotNo label true
  have hg (x) : 0 ≤ H g x := marks_nn _ _ _ _ _ _ _ _ _ _
  have hh := h.left_mean s hl hr hg
  refine le_trans (le_of_eq (class_congr ?_)) (hh.trans_eq ?_)
  · intro z hz
    have he := congrArg (fun z => z.2.left) (h.same z hz o ho)
    change (List.ofFn z.2).take i = (List.ofFn o.2).take i at he
    have hx (a) (ha : a ∈ U₀) : i ≤ pos a ∧ pos a < i+m := by
      have := hm a ha
      simp only [fromEnd,ite_true] at this
      have := hp a ha
      omega
    rw [classMarks,markedAt_part ht e slotNo label 1 hx true (by rw [List.length_ofFn]; omega),
      one_mul,he]
    rfl
  exact congrArg (expansion p (R-(i+j)) m * ·)
    (aligned_cost w (tax_charge ht e p w) (show Covariant ht e H from marks_covariant _ _ _ _ _ _ _ _) m g)

end LinearCycles.Pieces
end
