module

public import LinearCycles.SiteErasure

/-! For a set of lists through a fixed strong root use their global column copies. Each waiting family pays only for its own deleted rows. -/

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

def weighted (Γ : I → ℝ) (W : Item Ω → ℝ) (E : Finset (Item Ω)) :=
  ∑ t ∈ E, Γ t.1 * W t

def remoteFloor (S : Scheme V) := exp (-(100*S.horizon))

def Adequate (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) :=
  ∀ i v, D.strong i v → L.cap i v ≤ L.fee * remoteFloor S

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (Ω i)] in
theorem weighted_lower (hf : ∀ j, 1 ≤ Γ j) (hw : ∀ q, 0 ≤ W q) (E : Finset (Item Ω)) :
    (∑ q ∈ E, W q) ≤ weighted Γ W E :=
  sum_le_sum fun _ _ => le_mul_of_one_le_left (hw _) (hf _)

theorem row_fee (hw : ∀ q, 0 ≤ W q) (hs : L.Sites D W) (hu : L.Adequate S D)
    (he : ∀ t ∈ E, D.strong t.1 v ∧ v ∈ D.foot t)
    (hh : remoteFloor S ≤ weighted Γ W E) (i : I) :
    (∑ q ∈ E, family W i q) ≤ L.fee * weighted Γ W E := by
  by_cases hi : D.strong i v
  · exact (row_bound hw (fun q hq => (he q hq).2) hs i).trans
      ((hu i v hi).trans (mul_le_mul_of_nonneg_left hh L.nonneg))
  have hx : (∑ q ∈ E, family W i q) = 0 := by
    refine sum_eq_zero fun q hq => ?_
    have hn : q.1 ≠ i := fun heq => hi (heq ▸ (he q hq).1)
    simp [family,hn]
  rw [hx]
  exact mul_nonneg L.nonneg ((exp_pos _).le.trans hh)

theorem Fixed.erase_global (hf : Fixed B Γ Y ρ₀) (hw : ∀ q, 0 ≤ W q)
    (hs : L.Sites D W) (hu : L.Adequate S D)
    (he : ∀ t ∈ E, D.strong t.1 v ∧ v ∈ D.foot t)
    (hh : remoteFloor S ≤ weighted Γ W E)
    (hl : ∀ q ∈ E, ∀ t ∈ E, 1 ≤ L.globalRate S D q t * weighted Γ W E) (i : I) :
    L.total S D B Γ Y ρ₀ (trim E W) i ≤ L.total S D B Γ Y ρ₀ W i := by
  let b : Item Ω ⊕ Item Ω → ℝ := Sum.elim (fun _ => 0) (fun t => Γ t.1 * part E W t)
  have hb : (∑ c, b c) = weighted Γ W E := by
    simp only [Fintype.sum_sum_type,b,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add,
      part,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,weighted]
  have hp : 0 < ∑ c, b c := (lt_of_lt_of_le (exp_pos _) hh).trans_eq hb.symm
  refine hf.erase_rectangle hw (b := b) (η := L.fee) ?_ ?_ ?_ hp ?_ ?_
  · rintro (q|q)
    · exact le_rfl
    exact mul_nonneg (zero_le_one.trans (hf.premium _)) (part_nn hw E q)
  · rintro (q|q)
    · change family (trim E W) i q + 0 ≤ family W i q
      rw [add_zero]
      exact family_mono (trim_le hw E) i q
    change Γ q.1 * trim E W q + Γ q.1 * part E W q ≤ Γ q.1 * W q
    rw [← mul_add,trim_split]
  · rintro (q|q) hq
    · exact (lt_irrefl _ hq).elim
    exact le_rfl
  · rw [hb]
    exact row_fee hw hs hu he hh i
  intro q hq _ c hc
  rw [hb]
  cases c with
  | inl t => exact (lt_irrefl _ hc).elim
  | inr t =>
    have ht : t ∈ E := by
      by_contra hn
      simp [b,part,hn] at hc
    exact hl q hq t ht

end Limits

end LinearCycles.ListChoice
end
