module

public import LinearCycles.PaidErasure

/-! Erase all rows of one family visiting a site over its limit. Their local column copies have exactly the same mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}

def siteRows (D : Lists I V Ω) (i : I) (v : V) :=
  univ.filter fun q => q.1 = i ∧ v ∈ D.foot q

def Sites (L : Limits I V) (D : Lists I V Ω) (W : Item Ω → ℝ) :=
  ∀ i v, (∑ q ∈ siteRows D i v, W q) ≤ L.cap i v

theorem mem_siteRows : q ∈ siteRows D i v ↔ q.1 = i ∧ v ∈ D.foot q := by simp [siteRows]

theorem site_sum (D : Lists I V Ω) (s : State I V Ω) (i : I) (v : V) :
    (∑ q ∈ siteRows D i v, s.item q) = D.site s i v := by
  rw [siteRows,sum_filter,Fintype.sum_sigma,sum_eq_single_of_mem i (mem_univ _)]
  · simp [Lists.site,foot,State.item,sum_filter]
  exact fun j _ hj => by simp [hj]

theorem Sites.mono (hs : L.Sites D W) (he : ∀ q, W' q ≤ W q) : L.Sites D W' :=
  fun i v => (sum_le_sum fun q _ => he q).trans (hs i v)

theorem row_bound (hw : ∀ q, 0 ≤ W q) (he : ∀ q ∈ E, v ∈ D.foot q) (hs : L.Sites D W) (i : I) :
    (∑ q ∈ E, family W i q) ≤ L.cap i v := by
  simp only [family,← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hw q) (hs i v)
  intro q hq
  exact mem_siteRows.mpr ⟨(mem_filter.mp hq).2,he q (mem_filter.mp hq).1⟩

theorem Fixed.erase_site (hf : Fixed B Γ Y ρ₀) (hw : ∀ q, 0 ≤ W q)
    (he : L.cap j v < ∑ q ∈ siteRows D j v, W q) (S : Scheme V) (i : I) :
    L.total S D B Γ Y ρ₀ (trim (siteRows D j v) W) i ≤ L.total S D B Γ Y ρ₀ W i := by
  by_cases hi : i = j
  · subst i
    let E := siteRows D j v
    let b : Item Ω ⊕ Item Ω → ℝ := Sum.elim (part E W) (fun _ => 0)
    have hb : (∑ c, b c) = ∑ q ∈ E, W q := by
      simp only [Fintype.sum_sum_type,b,Sum.elim_inl,Sum.elim_inr,part_sum,sum_const_zero,add_zero]
    have ht : 0 < ∑ c, b c := ((L.positive _ _).trans he).trans_eq hb.symm
    refine hf.erase_rectangle hw (b := b) (η := 1) ?_ ?_ ?_ ht ?_ ?_
    · rintro (q|q)
      · exact part_nn hw E q
      exact le_rfl
    · rintro (q|q)
      · change family (trim E W) j q + part E W q ≤ family W j q
        by_cases hq : q.1 = j
        · simpa [family,hq] using (trim_split E W q).le
        have hh : q ∉ E := fun hx => hq (mem_siteRows.mp hx).1
        simp [family,hq,part,hh]
      change Γ q.1 * trim E W q + 0 ≤ Γ q.1 * W q
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (trim_le hw E q) (zero_le_one.trans (hf.premium _))
    · rintro (q|q) hq
      · exact le_rfl
      exact (lt_irrefl _ hq).elim
    · rw [one_mul,hb]
      exact sum_le_sum fun q hq => by simp [family,(mem_siteRows.mp hq).1]
    intro q hq _ c hc
    cases c with
    | inr t => exact (lt_irrefl _ hc).elim
    | inl t =>
      have ht' := (part_mem (show 0 < part E W t from hc)).1
      change 1 ≤ L.localRate D j q t * _
      have hu := L.local_le j (mem_siteRows.mp hq).2 (mem_siteRows.mp ht').2
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hu ht.le)
      rw [hb,div_mul_eq_mul_div,le_div_iff₀ (L.positive j v)]
      unfold E
      linarith only [he,L.positive j v]
  exact hf.erase_direct hw fun q hq h _ => (hi (h.symm.trans (mem_siteRows.mp hq).1)).elim

end Limits

end LinearCycles.ListChoice
end
