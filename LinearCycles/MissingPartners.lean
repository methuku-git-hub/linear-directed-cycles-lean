module

public import LinearCycles.ThinRect

/-! Partition mandatory offers at a surviving row into offers in the rectangle, offers to missing survivors and offers lost to deletion. -/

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

def missing (src dst : E → V) (m₀ : E → Prop) (S : Finset E) (b : Bool) (v : V)
    (B : Finset E) := mandatory src dst m₀ S (!b) v \ B

theorem mandatory_cover (ho : O ⊆ cells src dst) (hA : A ⊆ fiber src dst b v) (hx : x ∈ A)
    (S B : Finset E) :
    toMust O m₀ b x ⊆ lineAt (rect O b A B) b x ∪
      lineAt (rect O b A (missing src dst m₀ S b v B)) b x ∪ lineAt (rect O b A S) b x := by
  intro q hq
  obtain ⟨hq,hm⟩ := mem_filter.mp hq
  obtain ⟨hu,he⟩ := mem_line.mp hq
  have ha : endAt b q ∈ A := he.symm ▸ hx
  have hf : endAt (!b) q ∈ fiber src dst (!b) v :=
    mem_fiber.mpr ((same_port (ho hu) b).trans (mem_fiber.mp (hA ha)))
  have hh (T : Finset E) (ht : endAt (!b) q ∈ T) : q ∈ lineAt (rect O b A T) b x :=
    mem_line.mpr ⟨mem_rect.mpr ⟨hu,ha,ht⟩,he⟩
  by_cases hs : endAt (!b) q ∈ S
  · exact mem_union_right _ (hh _ hs)
  apply mem_union_left
  by_cases hb : endAt (!b) q ∈ B
  · exact mem_union_left _ (hh _ hb)
  exact mem_union_right _ (hh _ (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf,hm⟩,hs⟩,hb⟩))

include h in
theorem Clean.enough (ho : O ⊆ cells src dst) (hd : 1 ≤ 2*tiny D)
    (hA : A ⊆ fiber src dst b v) (ha : Disjoint S A) (B : Finset E) :
    9/20 * K * A.card ≤ ((rect O b A B).card:ℝ) +
      (rect O b A (missing src dst m₀ S b v B)).card := by
  let Y := missing src dst m₀ S b v B
  have ht : ∀ x ∈ A, 9/20*K ≤ ((lineAt (rect O b A B) b x).card:ℝ) +
      (lineAt (rect O b A Y) b x).card := by
    intro x hx
    have hs := disjoint_left.mp ha.symm hx
    have hh : ((toMust O m₀ b x).card:ℝ) ≤ (lineAt (rect O b A B) b x).card +
        (lineAt (rect O b A Y) b x).card + (lineAt (rect O b A S) b x).card := by
      exact_mod_cast (card_le_card (mandatory_cover ho hA hx S B)).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    linarith only [hh,(h.line hs b).1,h.lost (A := A) hd hs b]
  have hr := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ),sum_add_distrib,rect_sum,rect_sum] at hr
  exact hr

end LinearCycles.Cascade
end
