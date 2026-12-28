module

public import LinearCycles.ApproachSlot
public import LinearCycles.VisitGap

/-! A uniform conditional point estimate for every prescribed slot of a piece at least k full pieces from both ends of the core. This also applies after a fixed global translation. -/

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

theorem slotRate_anti (h : k ≤ l) : slotRate l ≤ slotRate k := by
  have hu : curved k ≤ curved l :=
    rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  unfold slotRate
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem slotRate_zero : 1 ≤ slotRate 0 := by
  simp only [slotRate,curved,Nat.cast_zero,Real.zero_rpow (by norm_num : (9:ℝ)/10 ≠ 0),zero_div,sub_zero]
  linarith [Real.add_one_le_exp 3]

theorem class_le_one {Ω : Type} [Fintype Ω] {P : Law Ω} {S : Finset Ω}
    (hs : 0 < Extraction.mass P.mass S) {F : Ω → ℝ} (hf : ∀ x ∈ S, F x ≤ 1) :
    classMean P S F ≤ 1 := by
  rw [classMean,div_le_iff₀ hs,one_mul]
  exact sum_le_sum fun x hx => mul_le_of_le_one_right (P.nonneg _) (hf x hx)

variable (s : Selected ht e p α ε H C u L b₀ w R)
variable (h : CoreClass ht e p R c w C n (i,j) A)
include s h

theorem CoreClass.prescribed (hi : i+k ≤ l) (hj : l+1+k ≤ R-j)
    (a₀ : Fin (p.radius+3)) (v : V) :
    classMean (cutLaw ht e p R c w) A (visitTest ht e l a₀ v) ≤ slotRate k := by
  by_cases hk : k = 0
  · subst k
    exact (class_le_one h.pos (fun _ _ => (atVertex_unit _ _).2)).trans slotRate_zero
  by_cases hc : l-i ≤ R-j-(l+1)
  · have hh := (h.bound_left s (by omega : i+j+(l-i+1) < R) a₀ v).trans
      (s.slot_rate (by omega : 2*(l-i)+1 ≤ R-(i+j)))
    rw [show i+(l-i) = l by omega] at hh
    exact hh.trans (slotRate_anti (by omega))
  have hh := (h.bound_right s (by omega : i+j+(R-j-(l+1)+1) < R) a₀ v).trans
    (s.slot_rate (by omega : 2*(R-j-(l+1))+1 ≤ R-(i+j)))
  rw [show R-(j+(R-j-(l+1)+1)) = l by omega] at hh
  exact hh.trans (slotRate_anti (by omega))

theorem CoreClass.translated (hi : i+k ≤ l) (hj : l+1+k ≤ R-j)
    (g : Aut X) (a₀ : Fin (p.radius+3)) (v : V) :
    classMean (cutLaw ht e p R c w) A
      (fun o => atVertex v (recording ht e p g (List.ofFn o.2) l a₀)) ≤
      8 * exp (3 - (k:ℝ)^((9:ℝ)/10)/20) := by
  have hh := h.prescribed s hi hj a₀ (g⁻¹ • v)
  refine le_trans (le_of_eq ?_) hh
  apply congrArg (classMean _ _)
  funext o
  simp only [visitTest,recording,atVertex,eq_inv_smul_iff]
  by_cases he : g • slotVisit ht e p l a₀.val (List.ofFn o.2) = v <;> simp [he]

end LinearCycles.Pieces
end
