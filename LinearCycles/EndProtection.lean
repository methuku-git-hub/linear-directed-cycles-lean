module

public import LinearCycles.EndAccount

/-! An inductive bound for omitted mass. It remains valid when list weights change between rounds, provided the current site caps hold. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}
variable {η : ℝ} {F : ∀ i, Option (Ω i) → Prop}
    {x : ∀ i, Option (Ω i)} {C : Finset I}
variable {τ : I → ℝ} {f : ∀ i, Ω i} (ht : D.Pins T N)

namespace Protected
variable (ha : Protected T p N k s τ)
include ht ha

omit [∀ i, Fintype (Ω i)] in
theorem next (hN : ChargeScale N) (hs : D.Short N)
    (hc : D.Survivors T (p^4) (heavyCut N) (D.forbidden s T (p^4) τ) x C)
    (hf : ∀ l ∈ active x, x l = some (f l))
    (hw : t.waiting = s.waiting \ C) (he : t.past = s.past ∪ D.acceptedEnds C f)
    (hh : ∀ i ∈ s.waiting, within (D.light T (p^4) (heavyCut N) i) (allowance N/2) x)
    (hb : ∀ i ∈ s.waiting, within (D.tinyPay T (p^4) i) (p*fineRate N) x) :
    Protected T p N (k+1) t (D.update s T (p^4) τ N x) := by
  refine ⟨ha.ceiling ht _ _,fun i hi => ?_⟩
  rw [hw] at hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have h₁ := accepted_debit ht hN hs hc hi (hh i hi)
  have h₂ : ∑ l ∈ C, D.tinyPay T (p^4) i l (x l) ≤ p*fineRate N :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun l _ _ => ht.bill_nn _ _ _ _).trans (hb i hi)
  rw [he]
  refine (cost_union ht _ _ _).trans ?_
  rw [hc.contact_sum hf hn,update,Nat.cast_add,Nat.cast_one]
  linarith only [h₁,h₂,ha.2 i hi]

omit [DecidableEq I] in
theorem skip (hc : D.Capped s T)
    (hk : allowance N + k * (p*fineRate N) ≤ 1/200) (hi : i ∈ s.waiting) :
    D.skipped s i ≤ 1/100 := by
  exact (hc.omitted ht i).trans ((ha.2 i hi).trans (by linarith only [hk,ha.1 i]))

omit [DecidableEq I] in
theorem ample (hc : D.Capped s T)
    (hk : allowance N + k * (p*fineRate N) ≤ 1/200)
    (hw : ∀ i ∈ s.waiting, 8/10 ≤ rawAmount s i) : D.Ample s := by
  intro i hi
  linarith only [hw i hi,ha.skip ht hc hk hi,D.split_mass s i]

end Protected

end Lists

end LinearCycles.ListChoice
end
