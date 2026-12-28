module

public import LinearCycles.RightClass
public import LinearCycles.SlotResponse

/-! A prescribed slot on a single piece has column sum one over all starts. The bound on the tax-weighted approach to a target also holds for a gap of length zero. -/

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

def atVertex (v x : V) : ℝ := if x = v then 1 else 0

omit [Fintype V] in
theorem atVertex_unit (v x : V) : 0 ≤ atVertex v x ∧ atVertex v x ≤ 1 := by
  unfold atVertex
  split <;> norm_num

theorem atVertex_sum (v : V) : ∑ x, atVertex v x = 1 := by simp [atVertex]

def oneSlot (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (a₀ : Fin (p.radius+3)) (b v : V) :=
  let D := model ht e p w
  D.slotRow ht e (last ht e p.radius (a₀,a₀)) 1 b v / D.sigma 1

theorem oneSlot_nn (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (a₀ : Fin (p.radius+3)) (b v : V) : 0 ≤ oneSlot ht e p w a₀ b v :=
  div_nonneg ((model ht e p w).slot_nonneg _ _ _ _ _ _)
    (total_nonneg _ (model ht e p w).test_unit _)

theorem oneSlot_mean (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (a₀ : Fin (p.radius+3)) (g : Aut X) (v : V) :
    (model ht e p w).keptAvg 1
      (fun x => atVertex v (g • finalAt ht e p.radius a₀.val x)) = oneSlot ht e p w a₀ (g • e) v := by
  let D := model ht e p w
  have hh := (final_slot ht e p w (a₀,a₀)).move_row (by decide : 0 < 1) ht g (g⁻¹ • v)
  rw [smul_inv_smul] at hh
  simp only [keptAvg,oneSlot,hh]
  refine congrArg (· / D.sigma 1) (avg_congr _ ?_)
  intro x _
  simp only [atVertex,atEnd,last,eq_inv_smul_iff,mul_ite,mul_one,mul_zero]

theorem oneSlot_first (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (a₀ : Fin (p.radius+3)) (g : Aut X) (v : V) :
    (model ht e p w).keptAvg 1
      (fun x => atVertex v (g • initial e p.radius a₀.val x)) = oneSlot ht e p w a₀ (g • e) v := by
  rw [← oneSlot_mean]
  apply kept_congr
  intro x hx
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hx
  rfl

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.slot_col (a₀ : Fin (p.radius+3)) (v : V) :
    ∑ b, oneSlot ht e p w a₀ b v = 1 := by
  have hp := (s.advance.1 1 (by have := s.scale.2; omega)).1
  simp only [oneSlot,← sum_div]
  rw [(final_slot ht e p w (a₀,a₀)).col (by decide : 0 < 1) ht v,div_self hp.ne']

theorem Selected.gap_test (hk : k < R) (g : Aut X) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    let D := model ht e p w
    D.keptAvg k (fun x => exp (-D.tax x) * f (g • endpoint ht e x)) ≤
      2*exp (-p.score k) * ∑ v, f v := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    have he : p.score 0 = 0 := by
      simp [s.plan.score_eq,Pieces.score,Real.zero_rpow (by norm_num : (9:ℝ)/10 ≠ 0)]
    rw [he,neg_zero,exp_zero,mul_one]
    apply kept_le _ (s.advance.1 _ hk).1
    intro x _
    refine (mul_le_of_le_one_left (hf _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr ((s.ready s.valid).tax _)))).trans ?_
    exact (single_le_sum (f := f) (fun i _ => hf i) (mem_univ _)).trans
      (le_mul_of_one_le_left (sum_nonneg fun i _ => hf i) (by norm_num))
  exact s.taxed_test h hk g f hf

end LinearCycles.Pieces
end
