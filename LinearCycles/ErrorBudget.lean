module

public import LinearCycles.MarkAllowance

/-! Combining local tests spends one explicit allowance per union. The bounds apply also when the tests depend on proofs of deterministic membership conditions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open Guards
variable {S : Finset ι} {N l m : ℕ} {Q R : (∀ i, Ω i) → Prop}
    {I : Type}
namespace Reliable
variable {P}

theorem lower (h : Reliable P S (Guards.allowance N m) Q) (hm : m ≤ l) :
    Reliable P S (Guards.allowance N l) Q :=
  h.weaken Subset.rfl (budget_mono hm)

theorem combine (hn : 1 ≤ (N:ℝ))
    (h : Reliable P S (Guards.allowance N m) Q) (g : Reliable P S (Guards.allowance N m) R) :
    Reliable P S (Guards.allowance N (m+1)) (fun x => Q x ∧ R x) :=
  h.both g ((add_le_add (one_le_pow₀ hn) le_rfl).trans (budget_step N m).le)

theorem whenever {E : Prop} {H : ℝ} (Q : E → (∀ i, Ω i) → Prop)
    (h : ∀ e, Reliable P S H (Q e)) :
    Reliable P S H (fun x => ∀ e, Q e x) := by
  by_cases he : E
  · exact (h he).congr fun x _ => ⟨fun hx _ => hx,fun hx => hx he⟩
  refine ⟨fun _ _ _ _ _ => by simp [he],?_⟩
  simp [he,Law.prob,(exp_pos _).le]

theorem across (M : Finset I) (Q : ∀ i ∈ M, (∀ i, Ω i) → Prop)
    (h : ∀ i hi, Reliable P S (Guards.allowance N m) (Q i hi))
    (hm : (M.card:ℝ) ≤ exp ((N:ℝ)^15)) :
    Reliable P S (Guards.allowance N (m+1)) (fun x => ∀ i, ∀ hi : i ∈ M, Q i hi x) :=
  many M (fun i x => ∀ hi : i ∈ M, Q i hi x) (fun i _ => whenever _ (h i)) hm
    (budget_step N m).le |>.congr (fun _ _ => ⟨fun hh i hi => hh i hi hi,fun hh i _ hi => hh i hi⟩)

theorem all_indices [Fintype I] (Q : I → (∀ i, Ω i) → Prop)
    (h : ∀ i, Reliable P S (Guards.allowance N m) (Q i))
    (hm : (Fintype.card I:ℝ) ≤ exp ((N:ℝ)^15)) :
    Reliable P S (Guards.allowance N (m+1)) (fun x => ∀ i, Q i x) :=
  (many univ Q (fun i _ => h i) (by rw [card_univ]; exact hm) (budget_step N m).le).congr
    (fun _ _ => by simp)

end Reliable

end LinearCycles.Law
end
