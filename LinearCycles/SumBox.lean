module

public import LinearCycles.Law

/-! Bound a sum by extending an injective list of coordinates to a finite product. No independence of the coordinates is assumed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open Finset
open scoped Classical

variable {A B Ω : Type} {s : Finset Ω} {f : Ω → ℝ}

theorem sum_box (U : Finset A) (W : Finset B) (a : Ω → A) (b : Ω → B) (F : A → B → ℝ)
    (hn : ∀ x ∈ U, ∀ y ∈ W, 0 ≤ F x y)
    (hi : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x = y)
    (hh : ∀ x ∈ s, a x ∈ U ∧ b x ∈ W ∧ f x ≤ F (a x) (b x)) :
    ∑ x ∈ s, f x ≤ ∑ u ∈ U, ∑ v ∈ W, F u v := by
  let g := fun x => (a x,b x)
  let G := fun z : A × B => F z.1 z.2
  have hg : Set.InjOn g s := by
    intro x hx y hy he
    exact hi x hx y hy (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hs : s.image g ⊆ U ×ˢ W := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(hh x hx).1,(hh x hx).2.1⟩
  refine le_trans (b := ∑ z ∈ s.image g, G z) ?_ ?_
  · rw [sum_image hg]
    exact sum_le_sum fun x hx => (hh x hx).2.2
  rw [← sum_product']
  exact sum_le_sum_of_subset_of_nonneg hs
    (fun z hz _ => hn z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2)

end LinearCycles.Pieces
end
