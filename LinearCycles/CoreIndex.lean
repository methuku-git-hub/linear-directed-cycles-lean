module

public import LinearCycles.RecordedNetwork

/-! Index the cores of a turn by their occurrences. The strong-root index restricts this finite type without identifying equal cores in different positions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}

def cores (z : s.turn.Ω) : List s.Core := (s.turn.parts z).filterMap Constituent.core
abbrev Index (z : s.turn.Ω) := Fin (s.cores z).length
abbrev atIndex (z : s.turn.Ω) (i : s.Index z) := (s.cores z).get i
abbrev Row (v : V) (d : ℕ) (z : s.turn.Ω) :=
  {i : s.Index z // (s.atIndex z i).sites.strong s.size d v}

abbrev atRow (v : V) (d : ℕ) (z : s.turn.Ω) (i : s.Row v d z) := s.atIndex z i.val

theorem width (z : s.turn.Ω) : Fintype.card (s.Index z) ≤ 18 := by
  change Fintype.card (Fin (s.cores z).length) ≤ 18
  rw [Fintype.card_fin]
  exact (List.length_filterMap_le _ _).trans (s.turn_width z)

theorem rows (v : V) (d : ℕ) (z : s.turn.Ω) : Fintype.card (s.Row v d z) ≤ 18 :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (s.width z)

theorem cost_eq (f : s.Core → ℝ) (z : s.turn.Ω) :
    (∑ i : s.Index z, f (s.atIndex z i)) = s.turn.cost (onCore f) z := by
  have he (l : List s.Constituent) : ((l.filterMap Constituent.core).map f).sum =
      (l.map (onCore f)).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [List.filterMap_cons,Constituent.core,onCore,Paths.extend,ih]
  have h := congrArg (fun l => (l.map f).sum) (List.ofFn_get (s.cores z))
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
  exact h.trans (he _)

theorem row_cost (v : V) (d : ℕ) {f : s.Core → ℝ} (hf : ∀ b, 0 ≤ f b) (z : s.turn.Ω) :
    (∑ i : s.Row v d z, f (s.atRow v d z i)) ≤ s.turn.cost (onCore f) z := by
  rw [← cost_eq]
  refine le_trans (le_add_of_nonneg_right ?_)
    (Fintype.sum_subtype_add_sum_subtype (fun i : s.Index z =>
      (s.atIndex z i).sites.strong s.size d v) (fun i => f (s.atIndex z i))).le
  exact sum_nonneg fun _ _ => hf _

variable {s}
theorem core_bill {f : s.Core → ℝ} (hf : ∀ b, 0 ≤ f b) (hb : 0 ≤ b)
    (hi : ∀ i h, s.average f i h ≤ b) (v : V) (d : ℕ) :
    s.turn.paths.bill (fun z => ∑ i : s.Row v d z, f (s.atRow v d z i)) ≤ 8*b := by
  refine le_trans ?_ (s.turn_bill hf hb hi)
  exact sum_le_sum fun u _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (s.row_cost v d hf z) (s.turn.paths.nonneg u y z)

end Selection

end LinearCycles.Pieces
end
