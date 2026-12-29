module

public import LinearCycles.AvailableRect

/-! Any retained subfamily containing all surviving mandatory arcs satisfies the rectangle lower bound in the smaller role. -/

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

def side (src dst : E → V) (T : Finset E) (b : Bool) (v : V) :=
  T.filter fun x => port src dst b x = v

omit [Fintype E] in
theorem mem_side : x ∈ side src dst T b v ↔ x ∈ T ∧ port src dst b x = v := mem_filter

theorem side_fiber : side src dst T b v ⊆ fiber src dst b v :=
  fun _ hx => mem_fiber.mpr (mem_side.mp hx).2

def Retains (S T : Finset E) (m₀ : E → Prop) :=
  T ⊆ univ \ S ∧ ∀ x ∉ S, m₀ x → x ∈ T

variable (ht : Retains S T m₀)
include ht in
theorem Retains.mandatory_sub : mandatory src dst m₀ S b v ⊆ side src dst T b v := by
  intro x hx
  obtain ⟨hf,hs⟩ := mem_sdiff.mp hx
  obtain ⟨he,hm⟩ := mem_filter.mp hf
  exact mem_side.mpr ⟨ht.2 _ hs hm,mem_fiber.mp he⟩

include ht in
theorem Retains.missing_small (hB : B ⊆ side src dst T (!b) v)
    (hs : (side src dst T (!b) v).card < A.card+B.card) :
    (missing src dst m₀ S b v B).card ≤ A.card := by
  have hu : missing src dst m₀ S b v B ⊆ side src dst T (!b) v \ B :=
    sdiff_subset_sdiff (ht.mandatory_sub) (Subset.refl _)
  have hh := card_le_card hu
  rw [card_sdiff_of_subset hB] at hh
  omega

include h ht in
theorem Clean.rect_smaller (ho : O ⊆ cells src dst) (hd : 1 ≤ 2*tiny D) (hk : 0 ≤ K)
    (hl : Large src dst O K D) (hg : Degree src dst m₀ D) (hu : LocalSize src dst D S)
    (hA : A ⊆ side src dst T b v) (hB : B ⊆ side src dst T (!b) v)
    (hs : (side src dst T (!b) v).card < A.card+B.card) (he : A.card ≤ B.card) :
    K * A.card / 10 ≤ ((rect (O \ F) b A B).card:ℝ) := by
  refine h.available ho hd hk hl (hA.trans side_fiber) (hB.trans side_fiber)
    (disjoint_left.mpr fun x hx ha => (mem_sdiff.mp (ht.1 (mem_side.mp (hA ha)).1)).2 hx)
    ?_ (ht.missing_small hB hs)
  have hb : B.Nonempty := card_pos.mp (by omega)
  have hh := many_retained hg hu (hb.mono (hB.trans side_fiber))
  have hm := card_le_card (ht.mandatory_sub (src := src) (dst := dst) (b := !b) (v := v))
  have hy : ((mandatory src dst m₀ S (!b) v).card:ℝ) ≤ 2*B.card := by
    exact_mod_cast (show (mandatory src dst m₀ S (!b) v).card ≤ 2*B.card by omega)
  unfold mandatory at hy
  linarith only [hy,hh]

end LinearCycles.Cascade
end
