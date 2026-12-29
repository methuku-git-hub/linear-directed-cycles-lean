module

public import LinearCycles.RecordedCosts

/-! A nonzero payment has a uniform lower bound even at a medium site. The upper bound at one site is two per constituent. -/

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
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
open Sites
variable {z : s.turn.Ω} (v : V) (y : s.Constituent)

include h in
theorem Constituent.price_floor (D₂ : ℕ) (hy : y.price D₂ v ≠ 0) :
    cutoff s.size D₂ ≤ y.price D₂ v := by
  by_cases hm : v ∈ y.stamps
  · exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.one)) (y.price_cover D₂ v hm)
  rw [price,ite_eq_right hm,zero_add] at hy ⊢
  cases y with
  | short => exact False.elim (hy rfl)
  | tail => exact False.elim (hy rfl)
  | exterior b _ =>
    change b.sites.charge s.size D₂ v ≠ 0 at hy
    change cutoff s.size D₂ ≤ b.sites.charge s.size D₂ v
    unfold Sites.Family.charge at hy ⊢
    split
    next h' =>
      have hc := (b.sites.mem_middle.mp h').1
      exact hc.trans (le_mul_of_one_le_left (b.sites.site_unit _).1
        (one_le_rpow h.one (by norm_num)))
    next h' => exact False.elim (hy (ite_eq_right h'))

theorem turn_floor (hz : (turnCosts a h).F z v ≠ 0) :
    cutoff s.size D₂ ≤ (turnCosts a h).F z v := by
  change s.turn.cost (fun y => y.price D₂ v) z ≠ 0 at hz
  change _ ≤ s.turn.cost (fun y => y.price D₂ v) z
  rw [← Itinerary.entry_sum] at hz ⊢
  obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero hz
  refine (Constituent.price_floor h v _ D₂ hp).trans ?_
  exact single_le_sum (fun j _ => ((s.turn.parts z).get j).price_nn D₂ v) hi

theorem turn_unit (z : s.turn.Ω) : (turnCosts a h).F z v ≤ 36 := by
  have hp (x : s.Constituent) : x.price D₂ v ≤ 2 := by
    have hm : x.middleFee D₂ v ≤ 1 := by
      cases x with
      | short => exact zero_le_one
      | tail => exact zero_le_one
      | exterior b _ =>
        change b.sites.charge s.size D₂ v ≤ 1
        unfold Sites.Family.charge
        split
        next he =>
          refine (mul_le_mul_of_nonneg_left (b.sites.mem_middle.mp he).2
            (by unfold inflation; positivity : 0 ≤ inflation s.size)).trans ?_
          rw [inflation,reserveLevel,← div_eq_mul_inv,div_le_one
            (rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one h.one) _)]
          exact rpow_le_rpow_of_exponent_le h.one (by norm_num)
        exact zero_le_one
    unfold Constituent.price
    split <;> linarith
  change s.turn.cost (fun y => y.price D₂ v) z ≤ _
  rw [← Itinerary.entry_sum]
  refine (sum_le_sum fun _ _ => hp _).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have h₁ : ((s.turn.parts z).length:ℝ) ≤ 18 := by exact_mod_cast s.turn_width z
  linarith

end Selection

end LinearCycles.Pieces
end
