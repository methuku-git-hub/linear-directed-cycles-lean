module

public import LinearCycles.SaturatedLoss

/-! A large witness forces a shortage in one role, many saturated cells or many internal offers. The stated fractions allow slack. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}
variable (w : Wiring src m₀)

def alarm (m₀ : E → Prop) (O F : Finset (Cell E)) (K : ℝ) (W : Finset E) : Prop :=
  (∃ b, (W.card:ℝ)/20 ≤ ((W.filter (short O m₀ K b)).card:ℝ)) ∨
  K*(W.card:ℝ)/2000 ≤ ((touching F W).card:ℝ) ∨
  K*(W.card:ℝ)/500 ≤ ((innerOffers O W).card:ℝ)

theorem loss_split :
    (W.card:ℝ) ≤ ((debt (reason w O F K) W).card:ℝ) +
      (W.filter (fun x => ∃ b, short O m₀ K b x)).card +
      (W.filter (fun x => ∃ b, spent F K b x)).card + (W.filter (w.poor W)).card := by
  let A := debt (reason w O F K) W
  let B := W.filter (fun x => ∃ b, short O m₀ K b x)
  let C := W.filter (fun x => ∃ b, spent F K b x)
  let T := W.filter (w.poor W)
  have hs : W ⊆ A ∪ B ∪ C ∪ T := by
    intro x hx
    by_cases h : reason w O F K W x
    · rcases h with h|h|h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)))
  have h := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)
  exact_mod_cast h

theorem alarm_of_paid (hk : 0 < K) (h : paid O (reason w O F K) K W)
    (hc : 10*(W.filter (w.poor W)).card ≤ 7*W.card) : alarm m₀ O F K W := by
  by_contra hf
  unfold alarm at hf
  push Not at hf
  obtain ⟨h₁,h₂,h₃⟩ := hf
  have ha := roles_count W (short O m₀ K) h₁
  have hb := roles_count W (spent F K) (spent_bound hk h₂)
  have hd : ((debt (reason w O F K) W).card:ℝ) < (W.card:ℝ)/25 := by
    apply lt_of_mul_lt_mul_left _ hk.le
    unfold paid at h
    linarith only [h,h₃]
  have he : 10*((W.filter (w.poor W)).card:ℝ) ≤ 7*(W.card:ℝ) := by exact_mod_cast hc
  linarith only [ha,hb,hd,he,loss_split (O := O) (F := F) (K := K) (W := W) w,
    Nat.cast_nonneg (α := ℝ) W.card]

end LinearCycles.Cascade
end
