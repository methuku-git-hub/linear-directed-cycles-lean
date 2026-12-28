module

public import LinearCycles.WalkParameters

/-! At graph order n, force a terminal hazard by n squared. These
normalized stopping weights use the actual raw and restricted laws. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}

structure Trial {V : Type} [Fintype V] {X : Digraph V} (_ht : VertexTransitive X)
    (e : V) (p : Plan) (α ε : ℝ) (H C u L b : ℕ) : Prop where
  plan : Calibrated p α ε H C u (Fintype.card V) L b
  ball : exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60))

abbrev limit (V : Type) [Fintype V] := (Fintype.card V)^2

def chance (ht : VertexTransitive X) (e : V) (p : Plan) (C : ℕ) (q : Edge X → ℝ) :=
  (model ht e p q).risk (hazardScale C)

theorem chance_bounds (i : ℕ) :
    0 ≤ chance ht e p C q i ∧ chance ht e p C q i ≤ 1 := by
  unfold chance risk
  split
  · exact hazard_range _ _
  exact ⟨zero_le_one,le_rfl⟩

variable (h : Trial ht e p α ε H C u L b)
include h

theorem Trial.order : 20 ≤ α*Fintype.card V := by
  apply h.plan.wide.order
  refine h.ball.le.trans ?_
  exact_mod_cast (show Nat.card (relationBall X e (u^60)) ≤ Fintype.card V by
    rw [← card_ball]; exact card_le_univ _)

theorem Trial.limit : 2 ≤ Pieces.limit V := by
  have hh := h.order
  have ha := h.plan.wide.upper
  have hn : 2 ≤ Fintype.card V := by
    exact_mod_cast (show (2:ℝ) ≤ Fintype.card V by
      linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (Fintype.card V))])
  exact hn.trans (le_self_pow₀ (by omega) (by decide))

theorem Trial.last : hazardScale C (Pieces.limit V) ≤ 4/5 := by
  have hn : (2:ℝ) ≤ Pieces.limit V := by exact_mod_cast h.limit
  have hc := h.plan.bounds.hazard
  have he := le_self_pow₀ (by linarith : (1:ℝ) ≤ Pieces.limit V) (by omega : C ≠ 0)
  exact (one_div_le_one_div_of_le (by norm_num) (hn.trans he)).trans (by norm_num)

theorem Trial.ready (hq : q ∈ domain (Edge X)) :
    (model ht e p q).Ready X e ε ((LinearCycles.ball X p.radius e).card:ℝ)⁻¹ (Pieces.limit V) (shortEnd u)
      (allowance ht e p q α) (hazardScale C) := by
  apply prepared ht e q h.plan.bounds _ hq
  apply h.plan.wide.cap_size
  rw [h.plan.radius,card_ball]
  exact h.ball.le

theorem Trial.forced (hq : q ∈ domain (Edge X)) :
    ∃ i < Pieces.limit V, chance ht e p C q i = 1 := by
  have hb := h.plan.bounds
  have hv : 20*(Fintype.card V:ℝ) ≤ α*(Pieces.limit V:ℝ) := by
    unfold Pieces.limit
    rw [Nat.cast_pow]
    linarith [mul_le_mul_of_nonneg_right h.order (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact (h.ready hq).forced_last hb.alpha hv rfl (mean_budget ht e q hb)
    (hb.lower _) h.limit h.last

theorem Trial.norm (hq : q ∈ domain (Edge X)) :
    ∑ i : Fin (Pieces.limit V), stop (chance ht e p C q) i.val = 1 := by
  obtain ⟨i,hi,he⟩ := h.forced hq
  exact terminal_norm _ hi he

theorem Trial.active (hq : q ∈ domain (Edge X))
    (hy : survival (chance ht e p C q) i ≠ 0) : i < Pieces.limit V := by
  obtain ⟨j,hj,he⟩ := h.forced hq
  exact lt_of_not_ge fun hi => earlier hy j (hj.trans_le hi) he

end LinearCycles.Pieces
end
