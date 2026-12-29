module

public import LinearCycles.ExitLoss
public import LinearCycles.ExitVicinity

/-! Deletion due to lost neighbors accounts for at most seven tenths of the deleted arcs. Stability persists when only optional arcs are removed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)
variable {S T : Finset E}

theorem loss (hs : Small src m S) : 10*(S.filter (w.poor S)).card ≤ 7*S.card := by
  let T := S.filter (w.poor S)
  let U := S.filter m
  have ha : T.filter m = U.filter (w.poor S) := filter_comm _ _ _
  have hb : T.filter (fun x => ¬ m x) ⊆ w.children U := by
    intro x hx
    obtain ⟨ht,hm⟩ := mem_filter.mp hx
    have h := (mem_filter.mp ht).2
    have hp := (Or.resolve_left h (fun h' => hm h'.1)).2
    exact mem_filter.mpr ⟨mem_univ _,hm,mem_filter.mpr ⟨hp,(w.parent_info x).2⟩⟩
  have hc := (card_le_card hb).trans (w.two_children U)
  have hd : T.filter (fun x => ¬ m x) ⊆ S.filter (fun x => ¬ m x) :=
    filter_subset_filter _ (filter_subset _ _)
  have hj := card_le_card hd
  have hh : 10*(U.filter (w.poor S)).card ≤ U.card := w.mandatory_loss hs
  have hu : U.card + (S.filter fun x => ¬m x).card = S.card := card_filter_add_card_filter_not _
  have hv : (T.filter m).card + (T.filter fun x => ¬m x).card = T.card :=
    card_filter_add_card_filter_not _
  rw [ha] at hv
  change 10*T.card ≤ _
  omega

def Stable (S : Finset E) := ∀ x ∈ S, ¬w.poor (univ \ S) x

theorem parent_kept (h : w.Stable S) (hx : x ∈ S) : w.parent x ∈ S := by
  by_cases hm : m x
  · rwa [w.parent_eq hm]
  by_contra hn
  exact h x hx (.inr ⟨hm,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩)

theorem many_kept (h : w.Stable S) (hx : x ∈ S) (hm : m x) : 900 ≤ w.links S x := by
  have hu : w.links (univ \ S) x < 100 := by
    by_contra! hn
    exact h x hx (.inl ⟨hm,hn⟩)
  have he : w.links S x + w.links (univ \ S) x = 1000 := by
    unfold links
    simp only [mem_sdiff,mem_univ,true_and]
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  omega

theorem down (h : w.Stable S) (ht : T ⊆ S) (hk : ∀ x ∈ S, m x → x ∈ T) :
    w.Stable T := by
  intro x hx he
  refine h x (ht hx) ?_
  have hf {y} (hy : m y) (hn : y ∈ univ \ T) : y ∈ univ \ S :=
    mem_sdiff.mpr ⟨mem_univ _,fun hs => (mem_sdiff.mp hn).2 (hk y hs hy)⟩
  rcases he with ⟨hm,he⟩|⟨hm,he⟩
  · refine .inl ⟨hm,he.trans (card_le_card ?_)⟩
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,hf (w.target_info j hm).2 (mem_filter.mp hj).2⟩
  exact .inr ⟨hm,hf (w.parent_info x).2 he⟩

end Wiring

end LinearCycles.Tour
end
