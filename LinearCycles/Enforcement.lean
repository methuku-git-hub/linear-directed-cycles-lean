module

public import LinearCycles.DeletionStep

/-! Iterate the paid deletions until all bounds hold. A combined price of at least one is already enough to erase a row and includes each of the two price tests. -/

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

def carriers (W : Item Ω → ℝ) := univ.filter fun q => 0 < W q

theorem trim_fewer (he : ∃ q ∈ E, 0 < W q) :
    (carriers (trim E W)).card < (carriers W).card := by
  obtain ⟨q,hq,hp⟩ := he
  refine card_lt_card ⟨?_,?_⟩
  · intro t ht
    obtain ⟨hu,hh⟩ := mem_filter.mp ht
    unfold trim at hh
    split at hh
    · exact (lt_irrefl _ hh).elim
    exact mem_filter.mpr ⟨hu,hh⟩
  intro h
  have hh := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ q,hp⟩))).2
  simp [trim,hq] at hh

theorem Fixed.enforce (hf : Fixed B Γ Y ρ₀) (hw : ∀ q, 0 ≤ W q) (hu : L.Adequate S D) :
    ∃ W' : Item Ω → ℝ, (∀ q, 0 ≤ W' q) ∧ (∀ q, W' q ≤ W q) ∧ L.Enforced S D B Γ Y W' ∧
      ∀ i, L.total S D B Γ Y ρ₀ W' i ≤ L.total S D B Γ Y ρ₀ W i := by
  induction hc : (carriers W).card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases he : L.Enforced S D B Γ Y W
    · exact ⟨W,hw,fun _ => le_rfl,he,fun _ => le_rfl⟩
    obtain ⟨E,hE,hp⟩ := hf.step hw hu he
    obtain ⟨W',hw',hl,ha,hh⟩ := ih _ ((trim_fewer hE).trans_eq hc) (trim_nn hw E) rfl
    exact ⟨W',hw',fun q => (hl q).trans (trim_le hw E q),ha,fun i => (hh i).trans (hp i)⟩

theorem Enforced.affordable (he : L.Enforced S D B Γ Y W) (hy : ∀ j, 0 ≤ Y j) :
    S.Affordable D B W L.size := fun q hq =>
  lt_of_le_of_lt (le_add_of_nonneg_right (signal_nn hy D q)) (he.cheap q hq)

theorem Enforced.protected (he : L.Enforced S D B Γ Y W) (hy : ∀ j, 0 ≤ Y j)
    (hj : 1 ≤ Y j) (hq : 0 < W q) : ¬ forbids D q j := by
  intro hh
  have hu : Y j ≤ signalPrice D Y q := by
    unfold signalPrice
    refine le_trans ?_ (single_le_sum (fun i _ => ?_) (mem_univ j))
    · simp [hh]
    split <;> [exact hy _;exact le_rfl]
  exact (not_le_of_gt (he.cheap q hq)) (hj.trans (hu.trans
    (le_add_of_nonneg_left (price_nn _ _ _ _ _ _))))

end Limits

end LinearCycles.ListChoice
end
