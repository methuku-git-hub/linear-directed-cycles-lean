module

public import LinearCycles.StableExits

/-! Every nonempty closed side of the retained exits contains a strict majority of the original mandatory exits at its center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)
variable {S : Finset E}

def Closed (S : Finset E) (P : E → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → undirected w.edge x y → P x → P y

def side (src : E → V) (m : E → Prop) (S : Finset E) (v : V) (P : E → Prop) :=
  (primary src m v).filter (fun x => x ∈ S ∧ P x)

theorem mem_side {P : E → Prop} :
    x ∈ side src m S v P ↔ x ∈ primary src m v ∧ x ∈ S ∧ P x := mem_filter

theorem closed_large (hs : w.Stable S) {P : E → Prop} (hp : w.Closed S P)
    (hx : x ∈ S) (hpx : P x) :
    (primary src m (src x)).card < 2*(side src m S (src x) P).card := by
  let v := src x
  let A := side src m S v P
  have hn : A.Nonempty := by
    have hh : P (w.parent x) := by
      by_cases hm : m x
      · rwa [w.parent_eq hm]
      exact hp hx (w.parent_kept hs hx) (.inl (.inr ⟨hm,rfl⟩)) hpx
    exact ⟨w.parent x,mem_filter.mpr ⟨mem_primary.mpr (w.parent_info x),w.parent_kept hs hx,hh⟩⟩
  have hu (y : E) (hy : y ∈ A) : 900 ≤ w.links A y := by
    obtain ⟨hy₀,hy₁,hy₂⟩ := mem_filter.mp hy
    obtain ⟨he,hm⟩ := mem_primary.mp hy₀
    refine (w.many_kept hs hy₁ hm).trans (card_le_card ?_)
    intro j hj
    have ht := (mem_filter.mp hj).2
    obtain ⟨he',hm'⟩ := w.target_info j hm
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_primary.mpr ⟨he'.trans he,hm'⟩,
      ht,hp hy₁ ht (.inl (.inl ⟨hm,j,rfl⟩)) hy₂⟩⟩
  by_contra! hl
  have he := (sum_le_sum hu).trans ((w.density (S := A) (v := v) (filter_subset _ _)).1 hl)
  rw [sum_const,smul_eq_mul] at he
  have := hn.card_pos
  omega

theorem closed_all (hs : w.Stable S) {P : E → Prop} (hp : w.Closed S P)
    (hx : x ∈ S) (hy : y ∈ S) (he : src x = src y) (hpx : P x) : P y := by
  by_contra hpy
  have hn : w.Closed S (fun z => ¬ P z) :=
    fun _ hx _ hy ha hn he => hn (hp hy hx (Or.symm ha) he)
  have ha := w.closed_large hs hp hx hpx
  have hb := w.closed_large hs hn hy hpy
  rw [← he] at hb
  let A := side src m S (src x) P
  let B := side src m S (src x) (fun z => ¬P z)
  have hd : Disjoint A B := disjoint_left.mpr fun _ h h' =>
    (mem_side.mp h').2.2 (mem_side.mp h).2.2
  have h : A ∪ B ⊆ primary src m (src x) := union_subset (fun _ h => (mem_side.mp h).1) (fun _ h => (mem_side.mp h).1)
  have ht := card_le_card h
  rw [card_union_of_disjoint hd] at ht
  unfold A B at ht
  omega

end Wiring

end LinearCycles.Tour
end
