module

public import LinearCycles.FirstExperiment
public import LinearCycles.PreciseColor

/-! Control both colors on lists of arcs in the product of the arc law and the independent turn seeds. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}

def colorAt (X : Digraph V) (A : Type) (d : Bool) : ∀ i, Outcome X A i → Prop
  | .inl b => color X d b
  | .inr _ => fun _ => False

def labelsOf (M : Finset (Arc V)) : Finset (Coordinate V) := M.image Sum.inl

omit [Fintype V] [Fintype A] in
theorem count_labels (x : Draw X A) :
    (observed (colorAt X A d) (labelsOf M) x).card =
      (observed (color X d) M (choices x)).card := by
  have he : observed (colorAt X A d) (labelsOf M) x =
      (observed (color X d) M (choices x)).image Sum.inl := by
    ext i
    simp only [observed,mem_filter,labelsOf,mem_image]
    cases i <;> simp [colorAt,choices]
  rw [he,card_image_of_injective _ Sum.inl_injective]

theorem expected_labels :
    expected (sample P a) (colorAt X A d) (labelsOf M) =
      expected (arcLaw X a) (color X d) M := by
  rw [expected,labelsOf,sum_image (Sum.inl_injective.injOn)]
  exact sum_congr rfl fun _ _ => rfl

def meanCount (X : Digraph V) (a : Rates p J) (M : Finset (Arc V)) (d : Bool) :=
  expected (arcLaw X a) (color X d) M

def inaccurate (X : Digraph V) (a : Rates p J) (M : Finset (Arc V)) (d : Bool) (T : ℝ)
    (x : Draw X A) := T/50 <
      |((observed (color X d) M (choices x)).card:ℝ) - meanCount X a M d|

theorem color_tail (ht : 0 < T) (he : meanCount X a M d ≤ T) :
    (independent (sample P a)).prob (inaccurate X a M d T) ≤ 2*exp (-(T/50000)) := by
  have hb := color_accuracy (sample P a) (colorAt X A d) (labelsOf M) ht
    ((expected_labels P a M d).trans_le he)
  simp only [expected_labels,count_labels] at hb
  exact hb

end LinearCycles.Sampling
end
