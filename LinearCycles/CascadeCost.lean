module

public import LinearCycles.StopCascade

/-! The offers newly internal to one deletion step remain inside any union of components containing that step. Earlier internal offers are counted separately. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {O : Finset (E × E)} {p : Finset E → E → Prop} {S H : Finset E}
  {K cap : ℝ}

def innerOffers (O : Finset (E × E)) (W : Finset E) := O.filter fun e => e.1 ∈ W ∧ e.2 ∈ W

theorem mem_innerOffers {e : E × E} :
    e ∈ innerOffers O W ↔ e ∈ O ∧ e.1 ∈ W ∧ e.2 ∈ W := mem_filter

theorem innerOffers_mono (h : U ⊆ W) : innerOffers O U ⊆ innerOffers O W :=
  fun _ he => by
    obtain ⟨ho,hx,hy⟩ := mem_innerOffers.mp he
    exact mem_innerOffers.mpr ⟨ho,h hx,h hy⟩

def fresh (O : Finset (E × E)) (S H : Finset E) := innerOffers O (S ∪ H) \ innerOffers O S

def Clique (N : E → Finset E) (H : Finset E) := ∀ x ∈ H, ∀ y ∈ H, y ∈ N x

structure Local (N : E → Finset E) (O : Finset (E × E)) (p : Finset E → E → Prop) : Prop where
  linked : ∀ e ∈ O, e.1 ∈ N e.2 ∧ e.2 ∈ N e.1
  mono : ∀ ⦃S W⦄, S ⊆ W → ∀ ⦃x⦄, p S x → p W x
  closed : ∀ ⦃W U⦄, Closed N W U → ∀ ⦃x⦄, x ∈ U → p W x → p U x

theorem fresh_touch {e : E × E} (he : e ∈ fresh O S H) : e.1 ∈ H ∨ e.2 ∈ H := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp he
  obtain ⟨ho,hx,hy⟩ := mem_innerOffers.mp h
  by_contra! hh
  exact h' (mem_innerOffers.mpr ⟨ho,(mem_union.mp hx).resolve_right hh.1,
    (mem_union.mp hy).resolve_right hh.2⟩)

theorem Local.internal (l : Local N O p) (hc : Closed N (S ∪ H) W) (hh : H ⊆ W) :
    fresh O S H ⊆ innerOffers O W := by
  intro e he
  obtain ⟨ho,hx,hy⟩ := mem_innerOffers.mp (mem_sdiff.mp he).1
  obtain ⟨ha,hb⟩ := l.linked e ho
  rcases fresh_touch he with hu|hu
  · exact mem_innerOffers.mpr ⟨ho,hh hu,hc (hh hu) hy hb⟩
  exact mem_innerOffers.mpr ⟨ho,hc (hh hu) hx ha,hh hu⟩

theorem Local.count (l : Local N O p) (hc : Closed N (S ∪ H) W) (hh : H ⊆ W) :
    (innerOffers O (W ∩ S)).card + (fresh O S H).card ≤ (innerOffers O W).card := by
  have hd : Disjoint (innerOffers O (W ∩ S)) (fresh O S H) :=
    disjoint_sdiff.mono_left (innerOffers_mono inter_subset_right)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (innerOffers_mono inter_subset_left) (l.internal hc hh))

theorem Closed.old (hc : Closed N (S ∪ H) W) : Closed N S (W ∩ S) :=
  fun _ hx _ hy he => mem_inter.mpr
    ⟨hc (mem_inter.mp hx).1 (mem_union_left _ hy) he,hy⟩

end LinearCycles.Cascade
end
