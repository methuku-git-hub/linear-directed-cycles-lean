module

public import LinearCycles.SoftAverage
public import LinearCycles.MarkAllowance

/-! Encode a comparison list by positions and sites. Repeated sites keep separate positions, so the ball bounds and the overlap sum count multiplicities exactly. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Tests Guards Encounters
variable {W : Kernel V} {I I' : Type} {U : Finset I} {z : I → V} {M ω t : ℝ}
  {N : ℕ} {Y : Finset V} {v : V}

def comparisons (W : Kernel V) (M : ℝ) (N : ℕ) (Y : Finset V) :=
  (shortSets (range (N^2) ×ˢ Y) (N^2)).filter fun A => LinearVisits W A Prod.snd M

theorem comparison_count (hn : 200 ≤ N) (hy : (Y.card:ℝ) ≤ exp ((N:ℝ)^10)) :
    ((comparisons W M N Y).card:ℝ) ≤ exp ((N:ℝ)^15) := by
  have hh := pattern_budget hn (D₀ := range (N^2)) (card_range _).le hy
  rw [card_range] at hh
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hh

omit [Fintype V] in
theorem encode_local (hu : U.card ≤ N^2) (hy : ∀ i ∈ U, z i ∈ Y) :
    ∃ A ∈ shortSets (range (N^2) ×ˢ Y) (N^2),
      ∀ f : V → ℝ, ∑ a ∈ A, f a.2 = ∑ i ∈ U, f (z i) := by
  let e := Fintype.equivFin ↥U
  let f := fun i : ↥U => ((e i).val,z i.val)
  have hi : Function.Injective f := fun i j he => e.injective (Fin.ext (congrArg Prod.fst he))
  refine ⟨U.attach.image f,mem_shortSets ?_ (card_image_le.trans (by simpa using hu)),?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    refine mem_product.mpr ⟨mem_range.mpr ((e i).isLt.trans_le ?_),hy i i.property⟩
    simpa using hu
  intro g
  rw [Finset.sum_image hi.injOn]
  exact Finset.sum_attach U (fun i => g (z i))

theorem encode_comparison (h : LinearVisits W U z M) (hu : U.card ≤ N^2)
    (hy : ∀ i ∈ U, z i ∈ Y) :
    ∃ A ∈ comparisons W M N Y, ∀ v, softHits W ω A Prod.snd v = softHits W ω U z v := by
  obtain ⟨A,hm,he⟩ := encode_local hu hy
  refine ⟨A,mem_filter.mpr ⟨hm,?_⟩,fun v => he (fun u => affinity W ω u v)⟩
  intro v r hr
  have hh := he (fun u => if u ∈ near W v r then (1:ℝ) else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans_le (h _ _ hr)

end LinearCycles.Pieces
end
