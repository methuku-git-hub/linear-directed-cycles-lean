module

public import LinearCycles.ExitDensity

/-! Only a tenth of a small set of deleted mandatory exits can have lost at least a tenth of their outgoing labels. -/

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

def poor (S : Finset E) (x : E) : Prop :=
  (m x ∧ 100 ≤ w.links S x) ∨ (¬ m x ∧ w.parent x ∈ S)

theorem poor_mono (hs : S ⊆ T) (hx : w.poor S x) : w.poor T x := by
  rcases hx with ⟨h,h'⟩|⟨h,h'⟩
  · exact .inl ⟨h,h'.trans (w.links_mono hs x)⟩
  exact .inr ⟨h,hs h'⟩

def Small (src : E → V) (m : E → Prop) (S : Finset E) : Prop :=
  ∀ v, 10^9*((S.filter m).filter (fun x => src x = v)).card ≤ (primary src m v).card

theorem links_at (S : Finset E) (hx : m x) (he : src x = v) :
    w.links S x = w.links ((S.filter m).filter (fun y => src y = v)) x := by
  unfold links
  refine congrArg Finset.card (filter_congr (fun j _ => ?_))
  obtain ⟨ha,hb⟩ := w.target_info j hx
  simp [ha,hb,he]

theorem links_small (hs : Small src m S) :
    ∑ x ∈ S.filter m, w.links S x ≤ 10*(S.filter m).card := by
  let T := S.filter m
  have ht : ∀ x ∈ T, src x ∈ T.image src := fun x h => mem_image_of_mem _ h
  change ∑ x ∈ T, w.links S x ≤ 10*T.card
  rw [← sum_fiberwise_of_maps_to ht,card_eq_sum_card_fiberwise ht,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  let A := T.filter fun x => src x = v
  have ha : A ⊆ primary src m v := by
    intro x hx
    obtain ⟨ht',he⟩ := mem_filter.mp hx
    exact mem_primary.mpr ⟨he,(mem_filter.mp ht').2⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ((w.density ha).2 (hs v))
  intro x hx
  obtain ⟨he,hm⟩ := mem_primary.mp (ha hx)
  exact w.links_at S hm he

theorem mandatory_loss (hs : Small src m S) :
    10*((S.filter m).filter (w.poor S)).card ≤ (S.filter m).card := by
  let T := (S.filter m).filter (w.poor S)
  have h (x) (hx : x ∈ T) : 100 ≤ w.links S x := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact (h₂.resolve_right (fun h => h.1 (mem_filter.mp h₁).2)).2
  have he := (sum_le_sum h).trans ((sum_le_sum_of_subset (filter_subset _ _)).trans (w.links_small hs))
  rw [sum_const,smul_eq_mul] at he
  change 10*T.card ≤ _
  omega

end Wiring

end LinearCycles.Tour
end
