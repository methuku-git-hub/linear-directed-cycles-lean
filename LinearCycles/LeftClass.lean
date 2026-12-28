module

public import LinearCycles.ExtensionMap

/-! Conditional expectation bound for any nonnegative test of a left extension of the core. The test includes the new boundary tag if desired. -/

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

def classMean {Ω : Type} [Fintype Ω] (P : Law Ω) (S : Finset Ω) (f : Ω → ℝ) :=
  (∑ x ∈ S, P.mass x * f x) / Extraction.mass P.mass S

theorem expand_pos (p : Plan) (k m : ℕ) : 0 < expansion p k m :=
  mul_pos (by norm_num) (exp_pos _)

theorem penalty_left (i j m : ℕ) : penalty (i+m,j) - penalty (i,j) ≤ curved m/100 := by
  change outsidePenalty (i+m) j - outsidePenalty i j ≤ _
  unfold outsidePenalty
  linarith [curved_sub i m]

theorem penalty_right (i j m : ℕ) : penalty (i,j+m) - penalty (i,j) ≤ curved m/100 := by
  change outsidePenalty i (j+m) - outsidePenalty i j ≤ _
  unfold outsidePenalty
  linarith [curved_sub j m]

variable (s : Selected ht e p α ε H C u L b₀ w R)
variable (h : CoreClass ht e p R c w C n (i,j) A) (hm : 0 < m) (hl : i+j+m < R)
include s h hm hl

theorem CoreClass.left_mean (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p w
    let P := cutLaw ht e p R c w
    classMean P A (fun o => F (addLeft i m o)) ≤
      expansion p (R-(i+j)) m * D.keptAvg m (fun y => exp (-D.tax y) * F y) := by
  let D := model ht e p w
  let P := cutLaw ht e p R c w
  let K := expansion p (R-(i+j)) m
  let S := A.image (addLeft i m)
  let Q := fun z : Fin (c.left+1) × Outside X p => z.2.left.drop i
  let G := fun y => K * (D.wordProb y * (exp (-D.tax y) * F y))
  let d₀ := cutExterior ht e p R c
  have he (o : CutWord X p R c) : Q (d₀ (i+m,j) o) = addLeft i m o :=
    (left_coords hm hl ht e o).2.2
  have hk : 0 ≤ K := (expand_pos _ _ _).le
  have hh : (∑ o ∈ A, P.mass o * F (addLeft i m o)) * 1 ≤
      Extraction.mass P.mass A * ∑ y ∈ S, G y := by
    refine h.compress (h.more_left hl) zero_le_one (fun _ _ => hf _) Q S G ?_ ?_ ?_ ?_ ?_
    · exact fun y _ => mul_nonneg hk (mul_nonneg (D.word_nn _) (mul_nonneg (exp_pos _).le (hf _)))
    · intro o ho
      rw [he]
      exact mem_image_of_mem _ ho
    · intro x hx y hy heq
      rw [he,he] at heq
      exact h.left_unique hm hl hx hy heq
    · intro o ho
      have hg := (left_coords hm hl ht e o).1
      have ht' : (d₀ (i+m,j) o).2.left.length < R :=
        (outside_lengths ht e (i := i+m) (j := j) (x := List.ofFn o.2)
          (by rw [List.length_ofFn]; omega)).1.trans_lt (by omega)
      have hu := s.left_price hg ht' (R-(i+j)) (penalty_left i j m)
      rw [he,mul_one]
      simp only [cutPrice,show R-(i+m+j) = R-(i+j)-m by omega]
      refine (mul_le_mul_of_nonneg_right hu (hf _)).trans_eq ?_
      dsimp only [D,K,G]
      ring
    intro x _ y _ heq
    rw [← he x,← he y]
    exact congrArg (fun z => F (Q z)) heq
  rw [mul_one] at hh
  apply (div_le_iff₀ h.pos).mpr
  rw [mul_comm _ (Extraction.mass _ _)]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  unfold G
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (D.word_sum S ?_ (fun y => mul_nonneg (exp_pos _).le (hf y))) hk
  intro y hy
  obtain ⟨o,_,rfl⟩ := mem_image.mp hy
  exact (left_coords hm hl ht e o).2.1

end LinearCycles.Pieces
end
