module

public import LinearCycles.RootAverage

/-! Read marks before the witness in reverse order and marks after it in forward order. The free-end estimates multiply across the two sides. -/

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

def awayFrom (U : Finset I) (pos : I → ℕ) (D i : ℕ) :=
  ∀ a ∈ U, pos a + D ≤ i ∨ i + D ≤ pos a

omit [Fintype V] in
theorem marks_gap (ht : VertexTransitive X) (e : V) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (g : Aut X) (hu : Z₁ ⊆ U₀) (hl : ∀ a ∈ Z₁, pos a < i)
    (hr : ∀ a ∈ U₀ \ Z₁, i+1 ≤ pos a ∧ pos a < R)
    (hx : x.length = i) (hy : y.length = 1) (hz : z.length = R-(i+1)) :
    markedAt ht e p U₀ pos slotNo label g (x++y++z) =
      markTest ht e p Z₁ (fun a => fromEnd false 0 i (pos a)) slotNo label false g x *
      markTest ht e p (U₀ \ Z₁) (fun a => fromEnd true (i+1) R (pos a)) slotNo label true
        (g * frame ht e (x++y)) z := by
  unfold markedAt
  rw [← prod_sdiff hu,mul_comm]
  congr 1
  · refine prod_congr rfl fun a ha => ?_
    have h := hl a ha
    rw [recording,earlier_visit ht e (by simp [hx,hy]; omega : pos a < (x++y).length),
      earlier_visit ht e (by omega : pos a < x.length)]
    simp only [readIndex,fromEnd,Bool.false_eq_true,ite_false,hx,Nat.sub_sub_self h.le]
  refine prod_congr rfl fun a ha => ?_
  have h := hr a ha
  have hh := later_visit ht e (x++y) (by omega : pos a-(i+1) < z.length) (slotNo a).val
  rw [show (x++y).length+(pos a-(i+1)) = pos a by rw [List.length_append]; omega] at hh
  rw [recording,hh,mul_smul]
  simp only [readIndex,fromEnd,ite_true,show pos a+1-(i+1)-1 = pos a-(i+1) by omega]

theorem Selected.one_root (s : Selected ht e p α ε H C u L b₀ w R)
    (hc : c.left < R) (hi : 0 < i) (hi' : i < R) (v : V) (a : Fin (p.radius+3))
    (slotNo : I → Fin (p.radius+3)) (label : I → V)
    (hd : shortEnd u+2 ≤ D) (hs : Apart U₀ pos D)
    (hp : ∀ a ∈ U₀, pos a < R) (hv : awayFrom U₀ pos D i) :
    Fintype.card V * (stationLaw ht e p R c w).mean (fun o =>
      rootedAt ht e p (markedAt ht e p U₀ pos slotNo label) v i a o.1 (List.ofFn o.2.2)) ≤
      32*(R:ℝ)^(C+1)*labelPrice p.radius α D^U₀.card := by
  let B := U₀.filter fun a => pos a < i
  let q := labelPrice p.radius α D
  let P := markTest ht e p B (fun a => fromEnd false 0 i (pos a)) slotNo label false
  let Q := markTest ht e p (U₀ \ B) (fun a => fromEnd true (i+1) R (pos a)) slotNo label true
  have hu : B ⊆ U₀ := filter_subset _ _
  have hl (a) (ha : a ∈ B) : pos a < i := (mem_filter.mp ha).2
  have hr (a) (ha : a ∈ U₀ \ B) : i+D ≤ pos a ∧ pos a < R := by
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp ha
    have he : ¬ pos a < i := fun h => hz' (mem_filter.mpr ⟨hz,h⟩)
    have := hv a hz
    exact ⟨by omega,hp a hz⟩
  have hr' (a) (ha : a ∈ U₀ \ B) : i+1 ≤ pos a ∧ pos a < R := by have := hr a ha; omega
  have h : RootFactor ht e p w i (R-(i+1)) (markedAt ht e p U₀ pos slotNo label) P Q
      (2*q^B.card) (2*q^(U₀ \ B).card) := by
    refine ⟨fun _ _ => (markedAt_unit _ _ _ _ _ _ _ _ _).1,marks_nn _ _ _ _ _ _ _ _,
      fun g _ _ _ => marks_gap ht e slotNo label g hu hl hr',marks_covariant _ _ _ _ _ _ _ _,
      marks_covariant _ _ _ _ _ _ _ _,?_,?_,mul_nonneg (by norm_num)
        (pow_nonneg (labelPrice_pos _ _ _).le _)⟩
    · intro b
      refine s.free_marks hi' hd false b slotNo label ((hs.restrict hu).from_end false
        (i := 0) (j := i) (fun a ha => ⟨Nat.zero_le _,hl a ha⟩)) ?_
      intro a ha
      have := hv a (hu ha)
      have := hl a ha
      simp only [fromEnd,Bool.false_eq_true,ite_false]
      omega
    intro b
    refine s.free_marks (by omega : R-(i+1) < R) hd true b slotNo label
      ((hs.restrict sdiff_subset).from_end true hr') ?_
    intro a ha
    have := hr a ha
    simp only [fromEnd,ite_true]
    omega
  refine (h.cut s hc hi (by omega) v a).trans_eq ?_
  rw [mul_mul_mul_comm (2:ℝ) _ 2,← pow_add,card_sdiff_of_subset hu,
    Nat.add_sub_of_le (card_le_card hu)]
  unfold q
  ring

end LinearCycles.Pieces
end
