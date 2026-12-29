module

public import LinearCycles.WitnessRange

/-! A maximal admissible deletion stops unless a tested list has a large rooted witness. Only validity on unions of components is required. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {L : Type} {J : L → Finset E} {b : L → ℝ}
  {P : Finset E → Prop} {S H : Finset E}

def Under (J : L → Finset E) (b : L → ℝ) (S : Finset E) : Prop :=
  ∀ l, ((S ∩ J l).card:ℝ) < b l

def Valid (N : E → Finset E) (P : Finset E → Prop) (S : Finset E) : Prop :=
  ∀ W ⊆ S, Closed N S W → P W

def Obstruction (N : E → Finset E) (J : L → Finset E) (b : L → ℝ)
    (P : Finset E → Prop) (cap : ℝ) :=
  ∃ l W, Rooted N (J l) W ∧ b l ≤ (W.card:ℝ) ∧
    (∀ t, ((W ∩ J t).card:ℝ) < b t + cap) ∧ P W

theorem under_more {cap : ℝ} (hs : Under J b S) (hh : (H.card:ℝ) ≤ cap) :
    Under J (fun l => b l + cap) (S ∪ H) := by
  intro l
  have hu : (S ∪ H) ∩ J l ⊆ (S ∩ J l) ∪ H := by
    intro x hx
    obtain ⟨ht,hx'⟩ := mem_inter.mp hx
    exact mem_union.mpr ((mem_union.mp ht).imp_left fun h => mem_inter.mpr ⟨h,hx'⟩)
  have hm := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hm
  exact hm.trans_lt (add_lt_add_of_lt_of_le (hs l) hh)

theorem obstruction {cap : ℝ} (hs : Under J (fun l => b l + cap) S)
    (hv : Valid N P S) (he : ¬Under J b S) : Obstruction N J b P cap := by
  unfold Under at he
  push Not at he
  obtain ⟨l,hl⟩ := he
  obtain ⟨W,hw,hi,hc,hr⟩ := rooted_part N (J l) S
  exact ⟨l,W,hr,hl.trans (Nat.cast_le.mpr (card_le_card hi)),fun t =>
    (Nat.cast_le.mpr (card_le_card (inter_subset_inter hw (Subset.refl _)))).trans_lt (hs t),
    hv W hw hc⟩

theorem stop [Fintype E] {cap : ℝ} (hb : ∀ l, 0 < b l) (hp : P ∅)
    (ho : ¬ Obstruction N J b P cap)
    (next : Finset E → Finset E → Prop)
    (step : ∀ S H, next S H → H.Nonempty ∧ Disjoint S H ∧ (H.card:ℝ) ≤ cap ∧
      (Valid N P S → Valid N P (S ∪ H))) :
    ∃ S, Under J b S ∧ Valid N P S ∧ ∀ H, ¬ next S H := by
  let D := univ.filter fun S => Under J b S ∧ Valid N P S
  have h : ∅ ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,fun l => by simpa using hb l,?_⟩
    intro W hw _
    rwa [subset_empty.mp hw]
  obtain ⟨S,hS,hm⟩ := exists_max_image D card ⟨_,h⟩
  obtain ⟨hs,hv⟩ := (mem_filter.mp hS).2
  refine ⟨S,hs,hv,?_⟩
  intro H hH
  obtain ⟨hn,hd,hh,he⟩ := step S H hH
  have hu : Under J b (S ∪ H) :=
    by_contra fun e => ho (obstruction (under_more hs hh) (he hv) e)
  have ha := hm (S ∪ H) (mem_filter.mpr ⟨mem_univ _,hu,he hv⟩)
  rw [card_union_of_disjoint hd] at ha
  have := hn.card_pos
  omega

end LinearCycles.Cascade
end
