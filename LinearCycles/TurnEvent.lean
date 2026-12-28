module

public import LinearCycles.WalkSample

/-! Transfer a one-turn event to the joint endpoint weights, including
coordinates of zero probability. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {J : Arc V → V → ℝ} {p : ℝ}
  {e f : Arc V}

theorem supported (X : Digraph V) (b : Rates p J) (x : Arc V → Choice X)
    (hx : (independent (arcLaw X b)).mass x ≠ 0) (e : Arc V)
    (he : ∃ d, color X d e (x e)) : J e (loc X x e) ≠ 0 := by
  obtain ⟨d,u,g,he⟩ := he
  have hn : (arcLaw X b e).mass (x e) ≠ 0 := fun h => hx (prod_eq_zero (mem_univ e) h)
  rw [loc,he,endpoint]
  intro hj
  simp [he,arcLaw,hj] at hn

theorem event_bound (X : Digraph V) (b : Rates p J) (q : Turn V)
    (A : (Arc V → Choice X) → Prop) (H : V → V → GroupOf X → Prop)
    (F : Triple V) (hF : ∀ a j c, 0 ≤ F a j c)
    (hh : ∀ a c, (flat (GroupOf X)).prob (H a c) = F a q.1.2 c)
    (h : ∀ x, Legal Z W q → J q.1 (loc X x q.1) ≠ 0 → J q.2 (loc X x q.2) ≠ 0 →
      A x → H (loc X x q.1) (loc X x q.2) (seed (x q.1))) :
    (independent (arcLaw X b)).mean (fun x =>
      if live (color X) Z W x q ∧ A x then 1 else 0) ≤ tally p J F q := by
  by_cases hl : Legal Z W q
  · let Y (u v : V) (g : GroupOf X) : ℝ := if H u v g then 1 else 0
    have h' (u v : V) : (flat (GroupOf X)).mean (Y u v) = F u q.1.2 v := hh u v
    have he := both_mean X b q hl.2.2.2 Y
    simp_rw [h'] at he
    rw [tally,← he,mean,mean]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : (independent (arcLaw X b)).mass x = 0
    · simp [hx]
    apply mul_le_mul_of_nonneg_left _ (Law.nonneg _ _)
    split
    next ha =>
      obtain ⟨⟨_,he,hf⟩,ha⟩ := ha
      have hv := h x hl (supported X b x hx q.1 he) (supported X b x hx q.2 hf) ha
      rw [weigh,ite_eq_left he,ite_eq_left hf]
      exact (ite_eq_left hv).symm.le
    unfold weigh Y
    split <;> first | exact le_rfl | split <;> first | exact le_rfl | split <;> norm_num
  simp only [live,hl,false_and,ite_false,Law.mean_const]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (b.nn _ _) (b.nn _ _)) (hF _ _ _))

end LinearCycles.Tests
end
