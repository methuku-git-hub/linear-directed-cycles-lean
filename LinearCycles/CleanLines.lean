module

public import LinearCycles.CleanExists

/-! In either role, offers to previously deleted partners are among the newly internal cells of a singleton step. -/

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

def mandatory (src dst : E → V) (m₀ : E → Prop) (S : Finset E) (b : Bool) (v : V) :=
  ((fiber src dst b v).filter m₀) \ S

omit [Fintype E] in
theorem inner_end (b : Bool) : q ∈ innerOffers O W ↔
    q ∈ O ∧ endAt b q ∈ W ∧ endAt (!b) q ∈ W := by
  cases b
  · exact mem_innerOffers
  rw [mem_innerOffers]
  change _ ↔ q ∈ O ∧ q.2 ∈ W ∧ q.1 ∈ W
  tauto

omit [Fintype E] in
theorem new_cell (ho : q ∈ O) (ha : endAt b q ∈ H) (hs : endAt b q ∉ S)
    (hb : endAt (!b) q ∈ S ∪ H) : q ∈ fresh O S H :=
  mem_sdiff.mpr ⟨(inner_end b).mpr ⟨ho,mem_union_right _ ha,hb⟩,
    fun hu => hs ((inner_end b).mp hu).2.1⟩

omit [Fintype E] in
theorem rect_bound (h : ∀ x ∈ A, ((lineAt O b x).card:ℝ) ≤ K) :
    ((rect O b A B).card:ℝ) ≤ K * A.card := by
  have hm : rect O b A B ⊆ O.filter (fun q => endAt b q ∈ A) :=
    fun _ hq => mem_filter.mpr ⟨(mem_rect.mp hq).1,(mem_rect.mp hq).2.1⟩
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,end_sum,mul_comm] at hh
  exact (Nat.cast_le.mpr (card_le_card hm)).trans hh

include h in
theorem Clean.line (hx : x ∉ S) (b : Bool) :
    K/2 ≤ ((toMust O m₀ b x).card:ℝ) ∧ ((lineAt F b x).card:ℝ) ≤ K/100 :=
  ⟨le_of_not_gt (fun he => h.1 x hx (.inl ⟨b,he⟩)),
   le_of_not_ge (fun he => h.1 x hx (.inr (.inl ⟨b,he⟩)))⟩

include h in
theorem Clean.lost (hd : 1 ≤ 2*tiny D) (hx : x ∉ S) (b : Bool) :
    ((lineAt (rect O b A S) b x).card:ℝ) ≤ K/20 := by
  have hu : lineAt (rect O b A S) b x ⊆ fresh O S {x} := by
    intro q hq
    obtain ⟨hu,he⟩ := mem_line.mp hq
    obtain ⟨ho,_,hb⟩ := mem_rect.mp hu
    exact new_cell ho (mem_singleton.mpr he) (he.symm ▸ hx) (mem_union_left _ hb)
  have hl := h.single (adj_refl src dst x) hd hx
  have he := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hu)
  linarith only [hl,he]

end LinearCycles.Cascade
end
