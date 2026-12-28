module

public import LinearCycles.ExtremeSlots

/-! Tag sizes, sums and all tests on tag positions are unchanged when the
first frame rotates. The raw tag still has the prescribed distribution. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

def label (τ : T → ℕ) (a : Letter X T) := τ a.2

variable (g : Aut X) (τ : T → ℕ)

omit [Fintype V] [Fintype T] in
theorem tag_turn (x : List (Letter X T)) (i : ℕ) :
    atTag (label τ) (turn (rotate g) x) i = atTag (label τ) x i := by
  unfold atTag
  rw [turn_part]
  by_cases h : i = 0
  · rw [ite_eq_left h]
    generalize part x i (i+1) = w
    cases w with
    | nil => rfl
    | cons a t => cases t <;> rfl
  rw [ite_eq_right h]

omit [Fintype V] [Fintype T] in
theorem tax_turn (x : List (Letter X T)) :
    taxSum (label τ) (turn (rotate g) x) = taxSum (label τ) x := by
  simp only [taxSum,turn_length,tag_turn]

omit [Fintype V] [Fintype T] in
theorem flag_turn (x : List (Letter X T)) (H : ℕ) :
    flag (large (label τ) H) (turn (rotate g) x) = flag (large (label τ) H) x := by
  cases x with
  | nil => rfl
  | cons a t => cases t <;> simp [flag,turn,large,label,rotate]

omit [Fintype V] [Fintype T] in
theorem inspect_turn (x : List (Letter X T)) (H : ℕ) (S : Finset ℕ) :
    inspect (flag (large (label τ) H)) 1 0 S (turn (rotate g) x) =
    inspect (flag (large (label τ) H)) 1 0 S x := by
  refine prod_congr rfl fun i _ => ?_
  rw [turn_part]
  split
  · exact flag_turn g τ _ H
  rfl

omit [Fintype V] [Fintype T] in
theorem spacing_turn (B : Finset ℕ) (x : List (Letter X T)) :
    spacing B (label τ) (turn (rotate g) x) = spacing B (label τ) x := by
  have he : Violation B (label τ) (turn (rotate g) x) ↔ Violation B (label τ) x := by
    simp only [Violation,turn_length,inspect_turn]
  simp only [spacing,he]

theorem raw_label (ht : VertexTransitive X) (e : V) (r : ℕ) (q : Edge X → ℝ) (P : Law T)
    (f : ℕ → ℝ) :
    (draw ht e r q P).mean (fun a => f (label τ a)) = P.mean (fun a => f (τ a)) :=
  second_avg _ P (fun a => f (τ a))

end LinearCycles.Pieces
end
