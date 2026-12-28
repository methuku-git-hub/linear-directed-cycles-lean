module

public import LinearCycles.CoreRead

/-! Basic conditional expectation identities on a finite class. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Extraction
variable {Ω I : Type} [Fintype Ω] {P : Law Ω} {S : Finset Ω}
    {F G : Ω → ℝ}

theorem class_sum (P : Law Ω) (S : Finset Ω) (B : Finset I) (H : I → Ω → ℝ) :
    classMean P S (fun x => ∑ i ∈ B, H i x) = ∑ i ∈ B, classMean P S (H i) := by
  simp only [classMean,Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm]

theorem class_const (hs : 0 < Extraction.mass P.mass S) (t : ℝ) :
    classMean P S (fun _ => t) = t := by
  rw [classMean,← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hs.ne'

theorem class_mono (h : ∀ x ∈ S, F x ≤ G x) : classMean P S F ≤ classMean P S G :=
  div_le_div_of_nonneg_right (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.nonneg _))
    (sum_nonneg fun x _ => P.nonneg x)

theorem class_congr (h : ∀ x ∈ S, F x = G x) : classMean P S F = classMean P S G :=
  le_antisymm (class_mono fun x hx => (h x hx).le) (class_mono fun x hx => (h x hx).ge)

theorem class_scale (P : Law Ω) (S : Finset Ω) (t : ℝ) (F : Ω → ℝ) :
    classMean P S (fun x => t * F x) = t * classMean P S F := by
  simp only [classMean,mul_left_comm (P.mass _) t,← Finset.mul_sum,mul_div_assoc]

theorem class_add (P : Law Ω) (S : Finset Ω) (F G : Ω → ℝ) :
    classMean P S (fun x => F x + G x) = classMean P S F + classMean P S G := by
  simp only [classMean,mul_add,sum_add_distrib,add_div]

end LinearCycles.Pieces
end
