module

public import LinearCycles.ErasurePrice

/-! Reduce the cost comparison for any erased set to bounds on its row weights and a subcollection of its column weights. -/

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

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem lost_eq (L : Limits I V) (S : Scheme V) (D : Lists I V Ω)
    (Γ : I → ℝ) (ρ₀ : ℝ) (P P' W : Item Ω → ℝ) (i : I) (E : Finset (Item Ω)) (q : Item Ω) :
    (L.charges S D Γ ρ₀ P W i).lost (L.charges S D Γ ρ₀ P' (trim E W) i) q =
      part E (family W i) q := by
  by_cases he : q ∈ E <;> by_cases hi : q.1 = i <;> simp [charges,Charges.lost,trim,family,part,he,hi]

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem part_family (hh : 0 < part E (family W i) q) : q ∈ E ∧ q.1 = i ∧ 0 < W q := by
  obtain ⟨he,hf⟩ := part_mem hh
  unfold family at hf
  split at hf
  · exact ⟨he,‹_›,hf⟩
  exact (lt_irrefl _ hf).elim

namespace Fixed
variable (hf : Fixed B Γ Y ρ₀) (hw : ∀ q, 0 ≤ W q)
include hf hw

theorem erase_direct (hp : ∀ q ∈ E, q.1 = i → 0 < W q → 1 ≤ L.prices S D B Y W q) :
    L.total S D B Γ Y ρ₀ (trim E W) i ≤ L.total S D B Γ Y ρ₀ W i := by
  refine (hf.reduced (trim_nn hw E) (trim_le hw E) L S D i).direct_total fun q he => ?_
  rw [lost_eq] at he
  obtain ⟨he,hi,hq⟩ := part_family he
  exact hp q he hi hq

theorem erase_rectangle {b : Item Ω ⊕ Item Ω → ℝ} {η : ℝ}
    (hb : ∀ c, 0 ≤ b c) (hc : ∀ c, weight Γ (trim E W) i c + b c ≤ weight Γ W i c)
    (hh : ∀ c, 0 < b c → η ≤ Sum.elim (fun _ => 1) (fun _ => L.fee) c)
    (hp : 0 < ∑ c, b c) (hu : ∑ r ∈ E, family W i r ≤ η * ∑ c, b c)
    (hl : ∀ q ∈ E, q.1 = i → ∀ c, 0 < b c → 1 ≤ L.coefficient S D i q c * (∑ c, b c)) :
    L.total S D B Γ Y ρ₀ (trim E W) i ≤ L.total S D B Γ Y ρ₀ W i := by
  refine (hf.reduced (trim_nn hw E) (trim_le hw E) L S D i).rectangle_total hb hc hh hp ?_ ?_
  · simp only [lost_eq,part_sum]
    exact hu
  intro q c hq hc'
  rw [lost_eq] at hq
  obtain ⟨he,hi,_⟩ := part_family hq
  exact (hl q he hi _ hc').trans
    (mul_le_mul_of_nonneg_right (L.rate_le S D i q c Γ _ W hf.slope) hp.le)

end Fixed
end Limits

end LinearCycles.ListChoice
end
