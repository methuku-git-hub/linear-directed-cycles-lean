module

public import LinearCycles.RetainedTour
public import LinearCycles.Active

/-! The two sampled colors give the required wiring. In any local deletion witness the wiring rules account for at most seven tenths of the arcs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

abbrev ExitWiring (R : Bool → Finset (Arc V)) := Wiring (start (R := R)) must

include s

theorem sample_wiring : Nonempty (ExitWiring R) := by
  apply wiring_exists
  intro v
  let H := primary (start (R := R)) must v
  let J := extra (start (R := R)) must v
  change J.card ≤ 2*H.card
  by_cases hv : v ∈ Z
  · let L := exits (start (R := R)) v
    have he : H.card + J.card = L.card := by
      have := card_filter_add_card_filter_not (s := L) must
      simpa only [L,H,J,exits,primary,extra,filter_filter] using this
    obtain ⟨h₁,h₂⟩ := enough s hv
    change 9/10*(p*B) ≤ (H.card : ℝ) at h₁
    change (L.card : ℝ) ≤ _ at h₂
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← he,Nat.cast_add] at h₂
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) H.card]
  have hj : J = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hv ((mem_extra.mp hx).1 ▸ active_start s x)
  simp [hj]

theorem sample_loss (w : ExitWiring R) (S : Finset (Active R))
    (h : ∀ v ∈ Z, ((S.filter (fun x => start x = v)).card : ℝ) ≤ 2*(p*B)/10^12) :
    10*(S.filter (w.poor S)).card ≤ 7*S.card := by
  apply w.loss
  intro v
  let U := (S.filter must).filter (fun x => start x = v)
  change 10^9*U.card ≤ _
  by_cases hv : v ∈ Z
  · have h₁ := (Nat.cast_le (α := ℝ)).mpr (card_le_card
      (show U ⊆ S.filter (fun x => start x = v) from filter_subset_filter _ (filter_subset _ _)))
    have h₂ := (enough s hv).1
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold primary
    push_cast
    linarith [h v hv,Nat.cast_nonneg (α := ℝ) U.card]
  have hj : U = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hv ((mem_filter.mp hx).2 ▸ active_start s x)
  simp [hj]

end LinearCycles.Tests
end
