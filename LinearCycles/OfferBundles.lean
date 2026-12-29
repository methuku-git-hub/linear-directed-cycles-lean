module

public import LinearCycles.ExitOptions
public import LinearCycles.ChargeSupport

/-! All turns a proposed cell can allow share their arrival. The number of turns per offer and offers per turn have the same constant bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

variable (w : ExitWiring R) {L : Finset (Cell (Active R))} {q : Turn V}

def bundles (L : Finset (Cell (Active R))) (i : ↥L) := (w.options i.val).image Tests.pair

theorem bundle_size (i : ↥L) : (bundles w L i).card ≤ 10^10 :=
  card_image_le.trans (w.option_size _)

theorem bundle_pair {p : Cell (Active R)} {i : ↥L} :
    Tests.pair p ∈ bundles w L i ↔ p ∈ w.options i.val :=
  by
    refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
    obtain ⟨p',hp',he⟩ := mem_image.mp h
    exact (forget_inj (unionArcs R) he : p' = p) ▸ hp'

theorem bundle_count (L : Finset (Cell (Active R))) (q : Turn V) :
    (univ.filter (fun i : ↥L => q ∈ bundles w L i)).card ≤ 10^10 := by
  by_cases h : ∃ p : Cell (Active R), q = Tests.pair p
  · obtain ⟨p,rfl⟩ := h
    refine le_trans ?_ (w.option_size p)
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    exact fun i hi => w.options_symm ((bundle_pair w).mp (mem_filter.mp hi).2)
  have hh (i : ↥L) : q ∉ bundles w L i := by
    intro he
    obtain ⟨p,_,hp⟩ := mem_image.mp he
    exact h ⟨p,hp.symm⟩
  simp [hh]

theorem bundle_ends {i : ↥L} (hq : q ∈ bundles w L i) :
    ends q ⊆ unionArcs R ∧ q.1 = i.val.1.val := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  refine ⟨?_,congrArg Subtype.val (w.mem_options.mp hp).1⟩
  intro b hb
  rcases (ends_pair _ _).mp hb with h|h
  · rw [h]; exact p.1.property
  rw [h]; exact p.2.property

theorem bundle_shared {i : ↥L} {t : Turn V} (hq : q ∈ bundles w L i) (ht : t ∈ bundles w L i) :
    ¬ Disjoint (ends q) (ends t) := by
  intro h
  have he := (bundle_ends w hq).2.trans (bundle_ends w ht).2.symm
  exact disjoint_left.mp h ((ends_pair q q.1).mpr (.inl rfl)) ((ends_pair t q.1).mpr (.inl he))

end LinearCycles.Tests
end
