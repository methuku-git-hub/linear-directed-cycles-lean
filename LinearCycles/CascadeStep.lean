module

public import LinearCycles.CascadeCost

/-! A single rule for dense sets of new internal offers covers both dense rectangles and single arcs with many lost partners. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {O : Finset (E × E)} {p : Finset E → E → Prop} {S H : Finset E}
  {K cap : ℝ}

def debt (p : Finset E → E → Prop) (W : Finset E) := W.filter fun x => ¬p W x

def paid (O : Finset (E × E)) (p : Finset E → E → Prop) (K : ℝ) (W : Finset E) : Prop :=
  K * (debt p W).card ≤ 20 * (innerOffers O W).card

def dense (O : Finset (E × E)) (K : ℝ) (S H : Finset E) : Prop :=
  K * H.card ≤ 20 * (fresh O S H).card

def Step (N : E → Finset E) (O : Finset (E × E)) (p : Finset E → E → Prop)
    (K cap : ℝ) (S H : Finset E) : Prop :=
  H.Nonempty ∧ Disjoint S H ∧ (H.card:ℝ) ≤ cap ∧ Clique N H ∧
    ((∀ x ∈ H, p S x) ∨ dense O K S H)

theorem Local.debt_old (l : Local N O p) (hw : W ⊆ S ∪ H) :
    debt p W ⊆ debt p (W ∩ S) ∪ H := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  exact mem_union.mpr ((mem_union.mp (hw hx)).imp_left fun h =>
    mem_filter.mpr ⟨mem_inter.mpr ⟨hx,h⟩,fun he => hn (l.mono inter_subset_left he)⟩)

theorem Local.advance (l : Local N O p) (hk : 0 ≤ K) (hs : Valid N (paid O p K) S)
    (hh : Step N O p K cap S H) : Valid N (paid O p K) (S ∪ H) := by
  obtain ⟨_,_,_,hc,hcost⟩ := hh
  intro W hw he
  by_cases ho : W ⊆ S
  · exact hs W ho (fun _ hx _ hy => he hx (mem_union_left _ hy))
  obtain ⟨x,hx,hn⟩ := not_subset.mp ho
  have hx' := (mem_union.mp (hw hx)).resolve_left hn
  have hi : H ⊆ W := fun y hy => he hx (mem_union_right _ hy) (hc x hx' y hy)
  have ha := hs _ inter_subset_right he.old
  unfold paid at ha ⊢
  have ht := l.debt_old hw
  rcases hcost with h|h
  · have hd : debt p W ⊆ debt p (W ∩ S) := by
      intro y hy
      refine (mem_union.mp (ht hy)).resolve_right fun h' => ?_
      exact (mem_filter.mp hy).2 (l.closed he (hi h') (l.mono subset_union_left (h y h')))
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hd)) hk).trans (ha.trans ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (innerOffers_mono inter_subset_left)))
      (by norm_num)
  have hu := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card ht).trans (card_union_le _ _))
  have hm := Nat.cast_le (α := ℝ) |>.mpr (l.count he hi)
  rw [Nat.cast_add] at hu hm
  unfold dense at h
  linarith only [mul_le_mul_of_nonneg_left hu hk,ha,h,hm]

end LinearCycles.Cascade
end
