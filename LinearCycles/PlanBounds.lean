module

public import LinearCycles.WalkPlan
public import LinearCycles.NumericCharge

/-! The numerical input for a graph-independent splitting budget.
Only the radius and the available horizon involve the raw graph law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real
variable {p : Plan} {α ε : ℝ} {H m C : ℕ}
variable (ht : VertexTransitive X) (e : V) (q : Edge X → ℝ)

structure Bounds (p : Plan) (α ε : ℝ) (H m C : ℕ) : Prop where
  alpha : 0 < α
  eps : 0 ≤ ε
  small : ε ≤ 1/2
  beta : 0 < p.beta
  narrow : p.beta ≤ α/2000
  dyadic : Lacunary p.sizes
  exp : 20 ≤ p.power
  minimum : ∀ i ∈ p.sizes, H < i
  start : 1 ≤ H
  threshold : 400 ≤ α*(H:ℝ)^9
  scale : 1 ≤ m
  hazard : 3 ≤ C
  geo : 6 ≤ p.cutoff
  long : ∀ l, p.cutoff ≤ 3*l → Long α l
  lower : ∀ l : ℕ, α*l ≤ p.score l
  upper : ∀ l : ℕ, p.score l ≤ 2*l
  total : 4 * (124416 * (1/(H:ℝ)) + tailCharge α p.cutoff ((p.radius+3)^2) + 1/(m:ℝ)) ≤ ε

theorem label_tax (p : Plan) (x : List (Letters X p)) :
    0 ≤ (model ht e p q).tax x := by
  simp only [model,taxSum]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem label_mean (p : Plan) :
    rawMean (model ht e p q).law (mark (p := p)) = rawMean p.tags sizeOfMark :=
  raw_label sizeOfMark ht e _ q p.tags (fun i => i)

theorem cap (p : Plan) (hq : q ∈ domain (Edge X)) :
    (model ht e p q).RawCap ((ball X p.radius e).card:ℝ)⁻¹ := by
  intro v
  simp only [model,endpoint_one]
  exact draw_cap ht hq e p.radius p.tags v

variable (h : Bounds p α ε H m C)
include h

theorem tag_data : (model ht e p q).TagData α H p.sizes (mark (p := p)) := by
  refine ⟨fun x hx => left_ne_zero_of_mul hx,?_,h.dyadic,h.start,
    fun i hi => (h.minimum _ hi).le,rfl,h.alpha,h.threshold,h.lower⟩
  intro a
  unfold mark
  cases a.2 with
  | none => exact Or.inl rfl
  | some j => exact Or.inr j.property

theorem layout : (model ht e p q).Layout X e α p.beta p.cutoff
    (metricEdges ht e p.radius p.horizon p.tags q) (first e p.radius) (last ht e p.radius) :=
  ⟨framed ht e p q,final_slot ht e p q,
   fun i _ y hx => initial_append e p.radius i.1.val hx y,
   metric_volume ht e p.radius p.horizon p.tags q,h.beta,h.narrow,h.geo,h.long⟩

theorem mean_budget :
    160*rawMean (model ht e p q).law (mark (p := p)) ≤ α := by
  rw [label_mean]
  have ht' := mark_mean p.prob h.dyadic (by linarith [h.exp]) (show 0 < H from h.start)
    (fun _ hi => (h.minimum _ hi).le)
  change rawMean p.tags sizeOfMark ≤ _ at ht'
  have hh : (1:ℝ) ≤ H := by exact_mod_cast h.start
  have hu : 2 / (H:ℝ)^(p.power-1) ≤ 2/(H:ℝ)^9 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) _)
      (pow_le_pow_right₀ hh (by have := h.exp; omega))
  have he := ht'.trans hu
  have hp : 0 < (H:ℝ) := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hp 9)
  linarith [(le_div_iff₀ (by positivity)).mp he,h.threshold]

end LinearCycles.Pieces
end
