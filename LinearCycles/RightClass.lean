module

public import LinearCycles.RightSum

/-! Conditional mean from the right end of the core. Sum over all possible starting vertices and average over the old tag before dividing by its strictly positive mass. -/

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

def rightBase (ht : VertexTransitive X) (e : V) (j m : ℕ) (o : CutWord X p R c) :=
  (cutExterior ht e p R c (0,j+m) o).2.base

omit [Fintype V] in
theorem rightBase_eq (ht : VertexTransitive X) (e : V) (o : CutWord X p R c) (hl : i+j+m < R) :
    (cutExterior ht e p R c (i,j+m) o).2.base = rightBase ht e j m o := by
  simp only [rightBase,cutExterior,exterior,outsideData,List.length_ofFn,
    cut_prefix _ (by omega : i ≤ R-(j+m)),cut_prefix _ (Nat.zero_le _)]

variable (s : Selected ht e p α ε H C u L b₀ w R)
variable (h : CoreClass ht e p R c w C n (i,j) A) (hm : 0 < m) (hl : i+j+m < R)

include h in
theorem CoreClass.tag_pos (ho : o ∈ A) :
    0 < p.tags.mass (cutExterior ht e p R c (i,j) o).2.seam := by
  let D := model ht e p w
  have hh := h.rate o ho
  unfold cutPrice Outside.price at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hh (exp_pos _).le)
    (mul_nonneg (D.word_nn _) (D.word_nn _))

include s h hm hl
theorem CoreClass.right_mean (ho : o ∈ A) (hg : ∀ b y, 0 ≤ G b y) (hf : ∀ b, FreeTag (G b)) :
    let P := cutLaw ht e p R c w
    let E := (cutExterior ht e p R c (i,j) o).2
    classMean P A (fun z => G (rightBase ht e j m z) (addRight ht e j m z)) ≤
      expansion p (R-(i+j)) m * backRead ht e w E.base m G := by
  let P := cutLaw ht e p R c w
  let K := expansion p (R-(i+j)) m
  let W := A.image (addRight ht e j m)
  let S := (univ : Finset (Option p.sizes)) ×ˢ (univ : Finset V) ×ˢ W
  let Q := fun z : Fin (c.left+1) × Outside X p => (z.2.seam,z.2.base,z.2.right.take m)
  let d₀ := cutExterior ht e p R c
  let E := (d₀ (i,j) o).2
  let f := fun z : CutWord X p R c => G (rightBase ht e j m z) (addRight ht e j m z)
  let g := fun a => K * rightCharge ht e w E.base E.seam G a
  have he (z : CutWord X p R c) :
      Q (d₀ (i,j+m) z) = ((d₀ (i,j+m) z).2.seam,rightBase ht e j m z,addRight ht e j m z) :=
    Prod.ext rfl (Prod.ext (rightBase_eq ht e z hl) (right_coords hm hl ht e z).2.2)
  have hk : 0 ≤ K := (expand_pos _ _ _).le
  have hh : (∑ z ∈ A, P.mass z * f z) * p.tags.mass E.seam ≤ Extraction.mass P.mass A * ∑ a ∈ S, g a := by
    refine h.compress (h.more_right hl) (p.tags.nonneg _) (fun _ _ => hg _ _) Q S g ?_ ?_ ?_ ?_ ?_
    · exact fun a _ => mul_nonneg hk (rightCharge_nonneg _ _ _ hg _)
    · intro z hz
      rw [he]
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩⟩
    · intro x hx y hy heq
      rw [he,he] at heq
      obtain ⟨ha,hb,hc⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
      exact h.right_unique hm hl hx hy hc ((rightBase_eq ht e x hl).trans
        (hb.trans (rightBase_eq ht e y hl).symm)) ha
    · intro z hz
      have hd := (right_coords hm hl ht e z).1
      have ht' : (d₀ (i,j+m) z).2.right.length < R :=
        (outside_lengths ht e (i := i) (j := j+m) (x := List.ofFn z.2)
          (by rw [List.length_ofFn]; omega)).2.trans_lt (by omega)
      have hu := s.right_price hd ht' (R-(i+j)) (penalty_right i j m)
      have h₀ : E = (d₀ (i,j) z).2 := congrArg Prod.snd (h.same o ho z hz)
      rw [he]
      unfold g
      rw [h₀]
      simp only [cutPrice,show R-(i+(j+m)) = R-(i+j)-m by omega,rightCharge,rightTest,d₀,
        ← rightBase_eq ht e z hl,hd.seam,hd.base,ite_true]
      refine (mul_le_mul_of_nonneg_right hu (hg (cutExterior ht e p R c (i,j+m) z).2.base (addRight ht e j m z))).trans_eq ?_
      dsimp only [K]
      ring
    intro x _ y _ heq
    have hh := congrArg Q heq
    rw [he,he] at hh
    exact congrArg (fun z => G z.1 z.2) (congrArg Prod.snd hh)
  have hw := right_charge_sum ht e w hg hf hm W (by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact (right_coords hm hl ht e z).2.1) E.base E.seam
  apply (div_le_iff₀ h.pos).mpr
  apply le_of_mul_le_mul_right _ (h.tag_pos ho)
  refine hh.trans ?_
  unfold g
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hk) h.pos.le).trans_eq ?_
  dsimp only [K,E,d₀]
  ring

end LinearCycles.Pieces
end
