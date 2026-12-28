module

public import LinearCycles.ShellWeights

/-! Sum over every ordered pair of slots, including repetitions. The estimate is uniform over the number of shells actually needed on the finite vertex set. -/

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
variable {I' Ω : Type} {U₁ : Finset I'} {z₂ : I' → V}

def overlapSum (W : Kernel V) (ω : ℝ) (U : Finset I) (z : I → V) (S : Finset I') (y : I' → V) :=
  ∑ a ∈ S, softHits W ω U z (y a)

def countNear (W : Kernel V) (U : Finset I) (z : I → V) (S : Finset I') (y : I' → V) (b : ℕ) :=
  ∑ a ∈ S, insideSet (neighborhood W U z b) (y a)

def ballRate (r K b : ℕ) := Encounters.rate ((r+3:ℕ):ℝ) (waitLength K b) / 2

theorem LinearVisits.soft_point (hv : LinearVisits W U₀ z₁ B)
    (hw : Light W) (hs : ∀ x y, best W x y = best W y x)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hb : 0 ≤ B) (r : ℕ) (hk : 2 ≤ K) (v : V) :
    overlapRate r K ω B * softHits W ω U₀ z₁ v ≤ ∑ b ∈ Icc 1 (shellLimit W),
      mixWeight b * (ballRate r K b * insideSet (neighborhood W U₀ z₁ b) v) := by
  refine (mul_le_mul_of_nonneg_left (hv.soft_sum hw hs hω hω' v) (overlapRate_pos r hk hω hb).le).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun b h => ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mix_price r hk hω hb (mem_Icc.mp h).1) (insideSet_nn _ _)

theorem LinearVisits.soft_exp (hv : LinearVisits W U₀ z₁ B)
    (hw : Light W) (hs : ∀ x y, best W x y = best W y x)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hb : 0 ≤ B) (r : ℕ) (hk : 2 ≤ K)
    (S : Finset I') (z : I' → V) :
    exp (overlapRate r K ω B * overlapSum W ω U₀ z₁ S z) ≤
      (1-∑ b ∈ Icc 1 (shellLimit W), mixWeight b) +
      ∑ b ∈ Icc 1 (shellLimit W), mixWeight b * exp (ballRate r K b * countNear W U₀ z₁ S z b) := by
  apply exp_mix _ (fun b => ballRate r K b * countNear W U₀ z₁ S z b)
  rw [overlapSum,Finset.mul_sum]
  refine (sum_le_sum fun a _ => hv.soft_point hw hs hω hω' hb r hk (z a)).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simp only [countNear,Finset.mul_sum]

variable [Fintype Ω] {P₁ : Law Ω} {A₁ : Finset Ω} {Y : Ω → I' → V}

theorem LinearVisits.soft_mean (hv : LinearVisits W U₀ z₁ B)
    (hw : Light W) (hs : ∀ x y, best W x y = best W y x)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hb : 0 ≤ B) (hk : 2 ≤ K)
    (ha : 0 < Extraction.mass P₁.mass A₁) (hc : 1 ≤ M)
    (he : ∀ b, classMean P₁ A₁ (fun o => exp (ballRate r K b * countNear W U₀ z₁ U₁ (Y o) b)) ≤ M) :
    classMean P₁ A₁ (fun o => exp (overlapRate r K ω B * overlapSum W ω U₀ z₁ U₁ (Y o))) ≤ M := by
  let S := Icc 1 (shellLimit W)
  let H := fun b o => exp (ballRate r K b * countNear W U₀ z₁ U₁ (Y o) b)
  let T := fun b o => mixWeight b * H b o
  refine le_trans (b := classMean P₁ A₁ (fun o => (1-∑ b ∈ S, mixWeight b) + ∑ b ∈ S, T b o))
    (class_mono fun o _ => hv.soft_exp hw hs hω hω' hb r hk U₁ (Y o)) ?_
  rw [class_add,class_const ha,class_sum _ _ _ T]
  have hh (b : ℕ) : classMean P₁ A₁ (T b) ≤ mixWeight b * M := by
    unfold T
    rw [class_scale]
    exact mul_le_mul_of_nonneg_left (he b) (mixWeight_nn b)
  have hu := sum_le_sum (s := S) fun b _ => hh b
  rw [← Finset.sum_mul] at hu
  have hh' : ∑ b ∈ S, mixWeight b ≤ 1 := mixWeight_sum _
  nlinarith

end LinearCycles.Pieces
end
