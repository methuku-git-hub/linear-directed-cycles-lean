module

public import LinearCycles.SlideBlock
public import LinearCycles.RetainedEnds
public import LinearCycles.CutSpend

/-! Local tests on either end of the word left by trimming. A test spanning a missing position is assigned value zero. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}

variable {A : Type}

def portion {A : Type} (b : Bool) (l : ℕ) (x : List A) :=
  if b then x.take l else x.drop (x.length-l)

def probe {A : Type} (b : Bool) (l : ℕ) (F : List A → ℝ) (x : List A) :=
  if l ≤ x.length then F (portion b l x) else 0

theorem probe_unit {F : List A → ℝ} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (b : Bool) (l : ℕ) (x : List A) : 0 ≤ probe b l F x ∧ probe b l F x ≤ 1 := by
  unfold probe
  split
  · exact hF _
  norm_num

theorem portion_length {x : List A} (b : Bool) (h : l ≤ x.length) :
    (portion b l x).length = l := by
  cases b <;> simp [portion]; all_goals omega

theorem probe_turn (s : Equiv.Perm A) (F : List A → ℝ) (l : ℕ) (x : List A) :
    probe true l F (turn s x) = probe true l (fun y => F (turn s y)) x := by
  have he : (turn s x).take l = turn s (x.take l) := by cases x <;> cases l <;> rfl
  simp only [probe,turn_length,portion,ite_true,he]

theorem probe_turn_right (s : Equiv.Perm A) {F : List A → ℝ} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (l : ℕ) (x : List A) :
    probe false l F (turn s x) ≤ probe false l F x + probe false l (fun y => F (turn s y)) x := by
  simp only [probe,turn_length,portion,Bool.false_eq_true,ite_false]
  split
  · by_cases hl : x.length-l = 0
    · rw [hl,List.drop_zero,List.drop_zero]
      exact le_add_of_nonneg_left (hF _).1
    have hd : (turn s x).drop (x.length-l) = x.drop (x.length-l) := by
      generalize x.length-l = n at *
      cases x <;> cases n <;> first | rfl | contradiction
    rw [hd]
    exact le_add_of_nonneg_right (hF _).1
  simp

theorem Selected.kept_probe (s : Selected ht e p α ε H C u L b w R)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hη : 0 ≤ η) (hf : (model ht e p w).keptAvg l F ≤ η)
    (hn : n < R) (b₀ : Bool) :
    (model ht e p w).keptAvg n (probe b₀ l F) ≤ 2*η := by
  let D := model ht e p w
  by_cases hl : l ≤ n
  · have he := D.kept_congr (F := probe b₀ l F) (G := fun x =>
      if b₀ then F (x.take l) else F (x.drop (n-l))) (n := n)
      (fun x hx => by cases b₀ <;> simp [probe,portion,hx,hl])
    refine he.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left hf (by norm_num)))
    cases b₀
    · have hh := D.kept_drop s.advance.1 s.plan.bounds.small hn (Nat.sub_le n l) (fun x => (hF x).1)
      rwa [Nat.sub_sub_self hl] at hh
    exact D.kept_take s.advance.1 s.plan.bounds.small hn hl (fun x => (hF x).1)
  apply D.kept_le (s.advance.1 _ hn).1
  intro x hx
  simp only [probe,hx,ite_eq_right hl]
  positivity

end LinearCycles.Pieces
end
