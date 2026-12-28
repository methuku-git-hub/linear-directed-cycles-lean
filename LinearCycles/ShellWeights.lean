module

public import LinearCycles.SoftShell

/-! A finite convex combination with the unused weight at zero. Inverse-square weights absorb both the comparison multiplicity and the waiting time. -/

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

def mixWeight (b : ℕ) := 1/2 * (1/(b:ℝ)^2)

theorem mixWeight_nn (b : ℕ) : 0 ≤ mixWeight b := by unfold mixWeight; positivity

theorem mixWeight_sum (m : ℕ) : ∑ b ∈ Icc 1 m, mixWeight b ≤ 1 := by
  let S := Icc 1 m
  have hh := square_tail (S.erase 1) (by decide : 1 ≤ 1) fun i hi => by
    obtain ⟨ha,hb⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (mem_Icc.mp hb).1 (Ne.symm ha)
  have ht : S ⊆ insert 1 (S.erase 1) := by
    intro i hi
    by_cases he : i = 1 <;> simp [he,hi]
  refine (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => mixWeight_nn i)).trans ?_
  rw [sum_insert (notMem_erase _ _)]
  unfold mixWeight
  rw [← Finset.mul_sum]
  norm_num at hh ⊢
  linarith

theorem exp_tangent (x y : ℝ) : exp x*(1-x) + exp x*y ≤ exp y := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith

theorem exp_mix (x : ℝ) (f : ℕ → ℝ) (m : ℕ) (hx : x ≤ ∑ b ∈ Icc 1 m, mixWeight b * f b) :
    exp x ≤ (1-∑ b ∈ Icc 1 m, mixWeight b) + ∑ b ∈ Icc 1 m, mixWeight b * exp (f b) := by
  have hh := sum_le_sum (s := Icc 1 m) fun b _ =>
    mul_le_mul_of_nonneg_left (exp_tangent x (f b)) (mixWeight_nn b)
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,mul_left_comm (mixWeight _) (exp x) (f _),
    ← Finset.mul_sum] at hh
  have hu := mul_le_mul_of_nonneg_left (exp_tangent x 0) (sub_nonneg.mpr (mixWeight_sum m))
  rw [exp_zero,mul_zero,add_zero,mul_one] at hu
  linarith only [hh,hu,mul_le_mul_of_nonneg_left hx (exp_pos x).le]

def overlapRate (r K : ℕ) (ω B : ℝ) :=
  1/(64*((r+3:ℕ):ℝ)*(K:ℝ)^2*(B+1)*softCost ω)

theorem overlapRate_pos (r : ℕ) (hk : 2 ≤ K) (hω : 0 < ω) (hb : 0 ≤ B) :
    0 < overlapRate r K ω B := by
  have hp : 0 < K := by omega
  have := softCost_pos hω
  unfold overlapRate
  positivity

theorem mix_price (r : ℕ) (hk : 2 ≤ K) (hω : 0 < ω) (hb : 0 ≤ B) (hi : 1 ≤ b) :
    overlapRate r K ω B * ballPrice ω B b ≤
      mixWeight b * (Encounters.rate ((r+3:ℕ):ℝ) (waitLength K b) / 2) := by
  have hp : 0 < K := by omega
  have hu : 1 ≤ (b:ℝ) := by exact_mod_cast hi
  have hn : 0 < (b:ℝ) := by linarith
  have := softCost_pos hω
  have hh : B * ((b:ℝ)+1)^2 ≤ 4*(B+1)*(b:ℝ)^3 := by
    have h₁ : ((b:ℝ)+1)^2 ≤ 4*(b:ℝ)^2 := by nlinarith
    have h₂ : (b:ℝ)^2 ≤ (b:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (b:ℝ))]
    linarith only [mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))) hb,show 0 ≤ (b:ℝ)^3 by positivity]
  unfold overlapRate ballPrice mixWeight Encounters.rate waitLength
  push_cast
  field_simp
  linarith only [hh]

end LinearCycles.Pieces
end
