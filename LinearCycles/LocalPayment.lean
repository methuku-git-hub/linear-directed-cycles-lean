module

public import LinearCycles.CodeScale

/-! Only crossing arcs close to the encoded set are charged for the
record. The same estimate works with a larger set of paying arcs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z S : Finset V}
open Real

def portion (C : V → V → Prop) (Z : Finset V) (W : Kernel V) :=
  ∑ i ∈ Z, ∑ j ∈ Z, if C i j then W i j else 0

def PaidBy (X : Digraph V) (r : ℕ) (S Z : Finset V) (W : Kernel V)
    (E : V → Prop) (C : V → V → Prop) :=
  ∀ a, E a → ∀ i ∈ Z, ∀ j ∈ Z, ¬(i ∈ S ↔ j ∈ S) →
    i ∈ around X (3*r) a → j ∈ around X (3*r) a → 0 < W i j → C i j

theorem minority_local (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) {r : ℕ} (hg : Span X r K) (e : V) (S : Finset V)
    (E : V → Prop) (C : V → V → Prop)
    (hc : PaidBy X r S Z (arcWeight T Z e) E C)
    (d : V → Prop) (hd : ∀ a, 1/2 ≤ ∑ i ∈ colors S (d a) Z, precedes T Z e a i) :
    (∑ a, if E a then ∑ j ∈ colors S (¬ d a) Z, follows T Z e a j else 0) ≤
      4 * portion C Z (arcWeight T Z e) := by
  have hs' : τ ≤ 1/4 := by linarith
  simp_rw [← assigns e S d hd]
  rw [← sum_filter,sum_comm,portion,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  split
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      assigns_nonnegative h hs' _ _ _ _ _ _)).trans (assigns_budget h hs' e S d hd i j)
  next hn =>
    rw [mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro a ha
    by_contra he
    obtain ⟨hi,hj,hne,hi',hj',hu⟩ := assigns_support c h hk hb hp hs hg e S d a i j he
    exact hn (hc a (mem_filter.mp ha).2 i hi j hj hne hi' hj' hu)

theorem encode_region (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) (hd : 0 < D) (hS : S ⊆ Z)
    {r : ℕ} (hg : Span X r K) (e : V) (hr : ∀ v, 99/100 ≤ reverseMass K D R v)
    {L : ℝ} (hL : 16 ≤ L) (hD : 2*10^9*L ≤ D/20)
    (hvol : ((around X (3*r) e).card : ℝ) ≤ exp L)
    (P : Finset V) (E : V → Prop) (C : V → V → Prop)
    (hm : ∀ v ∈ P, Mixed K Z B S v) (he : ∀ v ∈ P, ∀ a ∈ around X r v, E a)
    (hc : PaidBy X r S Z (arcWeight T Z e) E C) :
    ∃ A : Record.Code V (around X (3*r) e).card,
      Record.Describes (decoder K D B R Z T e) (fun v => score K Z B v S) P (10^9*L) A ∧
      (∀ a ∈ Record.sites A, E a) ∧
      (∀ a l b j, A a = some (l,b,some j) → j ∈ around X (3*r) a) ∧
      ((Record.sites A).card : ℝ) ≤ 16*Record.rate L (D/20)*portion C Z (arcWeight T Z e) := by
  have hs' : τ ≤ 1/4 := by linarith
  choose d hd' using fun a => majority Z S (precedes T Z e a)
    (preceding_law ht c h hb hp hs' e a)
  have hi := cut_input ht c h hk hb hp hs hd hS hg e d hr P E hm he
  obtain ⟨A,ha,hE,hf,hc'⟩ := Record.local_code hi ht e hL hD hvol
  refine ⟨A,ha,hE,fun a l b j hj => center_near c h hk hb (by nlinarith) hg e a j
    (hf a l b j hj),hc'.trans ?_⟩
  have ht₀ : 0 ≤ 4*Record.rate L (D/20) := by
    have : 0 < L := by linarith
    unfold Record.rate; positivity
  exact (mul_le_mul_of_nonneg_left (minority_local c h hk hb hp hs hg e S E C hc d hd') ht₀
    ).trans_eq (by ring)

end LinearCycles.Kernel
end
