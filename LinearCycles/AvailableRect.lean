module

public import LinearCycles.MissingPartners

/-! An imbalance of one is enough. In either role the rectangle contains at least one tenth of the offer scale per member of the smaller side. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}
variable {w : Wiring src m₀} {A B T : Finset E}
variable (h : Clean (adjacent src dst) O (reason w O F K) K (2*tiny D) S)

def Large (src dst : E → V) (O : Finset (Cell E)) (K D : ℝ) :=
  ∀ b v A B, A ⊆ fiber src dst b v → B ⊆ fiber src dst (!b) v →
    tiny D ≤ (A.card:ℝ) → 4/10 * D ≤ (B.card:ℝ) →
    K * A.card / 5 ≤ ((rect O b A B).card:ℝ)

include h in
theorem Clean.rect_lower (ho : O ⊆ cells src dst) (hd : 1 ≤ 2*tiny D) (hk : 0 ≤ K)
    (hl : Large src dst O K D) (hA : A ⊆ fiber src dst b v) (hB : B ⊆ fiber src dst (!b) v)
    (ha : Disjoint S A) (hb : 4/10 * D ≤ (B.card:ℝ))
    (hm : (missing src dst m₀ S b v B).card ≤ A.card) :
    K * A.card / 5 ≤ ((rect O b A B).card:ℝ) := by
  rcases le_total (tiny D) (A.card:ℝ) with hs|hs
  · exact hl b v A B hA hB hs hb
  let Y := missing src dst m₀ S b v B
  have hy : Y ⊆ fiber src dst (!b) v := by
    intro y he
    exact (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp he).1).1).1
  have hu : Disjoint S Y := disjoint_left.mpr fun _ hx he =>
    (mem_sdiff.mp (mem_sdiff.mp he).1).2 hx
  have ht := h.thin hk hA hy ha hu hm hs
  have hh := h.enough ho hd hA ha B
  unfold Y at ht
  linarith only [hh,ht,show 0 ≤ K*A.card by positivity]

omit [Fintype E] in
theorem rect_sub (O F : Finset (Cell E)) (b : Bool) (A B : Finset E) :
    ((rect O b A B).card:ℝ) ≤ ((rect (O \ F) b A B).card:ℝ) + (rect F b A B).card := by
  have hu : rect O b A B ⊆ rect (O \ F) b A B ∪ rect F b A B := by
    intro q hq
    obtain ⟨ho,hh⟩ := mem_rect.mp hq
    by_cases hf : q ∈ F
    · exact mem_union_right _ (mem_rect.mpr ⟨hf,hh⟩)
    exact mem_union_left _ (mem_rect.mpr ⟨mem_sdiff.mpr ⟨ho,hf⟩,hh⟩)
  exact_mod_cast (card_le_card hu).trans (card_union_le _ _)

include h in
theorem Clean.available (ho : O ⊆ cells src dst) (hd : 1 ≤ 2*tiny D) (hk : 0 ≤ K)
    (hl : Large src dst O K D) (hA : A ⊆ fiber src dst b v) (hB : B ⊆ fiber src dst (!b) v)
    (ha : Disjoint S A) (hb : 4/10 * D ≤ (B.card:ℝ))
    (hm : (missing src dst m₀ S b v B).card ≤ A.card) :
    K * A.card / 10 ≤ ((rect (O \ F) b A B).card:ℝ) := by
  have ht := h.rect_lower ho hd hk hl hA hB ha hb hm
  have hh := rect_bound (A := A) (B := B)
    (fun x hx => (h.line (disjoint_left.mp ha.symm hx) b).2)
  linarith only [ht,hh,rect_sub O F b A B,show 0 ≤ K*A.card by positivity]

end LinearCycles.Cascade
end
