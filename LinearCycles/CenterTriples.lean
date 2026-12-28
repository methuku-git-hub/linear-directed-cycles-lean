module

public import LinearCycles.Pruned

/-! Relative summand bound for sampling the middle vertices. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel.Prune
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K : Kernel V}
  {U : Triple V} {τ : ℝ} {M N : Mask V}

def excludedMass (K : Kernel V) (M : Mask V) (a : V) :=
  ∑ b, ∑ v, if M a v b then K a v * K v b else 0

theorem prune_test (ht : VertexTransitive X) (hk : Stochastic X K)
    (hm : Invariant X M) (hl : ∀ a, excludedMass K M a ≤ τ^4)
    (hp : 0 < τ) (hs : τ ≤ 1/4) :
    ∃ T R, Pruned X K τ T R ∧ ∀ a v b, M a v b → T a v b = 0 := by
  let U := available (full K) M
  have he (a : V) : 1 - row (outer U) a ≤ τ^4 := by
    have h₁ : ∑ b, two K a b = 1 := (conv_stochastic hk hk).row a
    refine le_trans ?_ (hl a)
    rw [← h₁]
    unfold row outer two excludedMass
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro b _
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro v _
    by_cases h : M a v b <;> simp [U,available,full,h]
  obtain ⟨T,R,h,hT⟩ := prune ht hk (avail_sym (full_sym hk) hm)
    (by intro a v b; by_cases e : M a v b <;> simp [available,full,e]) he hp hs
  refine ⟨T,R,h,fun a v b e => le_antisymm ?_ (h.nonneg a v b)⟩
  exact (hT a v b).trans_eq (ite_eq_left e)

theorem center_triples {D ξ : ℝ} (ht : VertexTransitive X) (hk : Stochastic X K)
    (hD : 0 < D) (he : ∀ a, badMiddle K D a ≤ ξ)
    (hm : Invariant X M) (hl : ∀ a, excludedMass (Q K) M a ≤ ξ)
    (hp : 0 < τ) (hs : τ ≤ 1/4) (hξ : 3*ξ ≤ τ^4) :
    ∃ T R, Pruned X (Q K) τ T R ∧
      (∀ a v b, M a v b → T a v b = 0) ∧
      ∀ a v b, T a v b ≤ 2*D⁻¹*(τ^4)⁻¹ * outer T a b := by
  let F : Mask V := fun a v b =>
    Q K a v * Q K v b > (D/2)⁻¹ * two (Q K) a b ∨ M a v b
  have hq := Q_stochastic hk
  have h₂ : Sym X (two (Q K)) := (conv_stochastic hq hq).inv
  have hi : Invariant X F := by
    intro g a v b
    simp only [F,hq.inv,h₂ g,hm g]
  have hc (a : V) : excludedMass (Q K) F a ≤ τ^4 := by
    refine le_trans ?_ ((add_le_add (Q_middle hk hD he a) (hl a)).trans (by linarith))
    unfold excludedMass badMiddle
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have h₀ := mul_nonneg (hq.nonneg a v) (hq.nonneg v b)
    unfold F
    split_ifs <;> first | linarith | tauto
  obtain ⟨T,R,h,hT⟩ := prune_test ht hq hi hc hp hs
  refine ⟨T,R,h,fun a v b e => hT a v b (.inr e),?_⟩
  intro a v b
  have ho : T a v b ≤ outer T a b :=
    single_le_sum (fun j _ => h.nonneg a j b) (mem_univ v)
  by_cases hz : T a v b = 0
  · have h₀ := (h.nonneg _ _ _).trans ho
    rw [hz]; positivity
  have he' : 0 < outer T a b := (lt_of_le_of_ne (h.nonneg _ _ _) (Ne.symm hz)).trans_le ho
  have ht' := (h.pair a b).resolve_left he'.ne'
  have hb : Q K a v * Q K v b ≤ (D/2)⁻¹ * two (Q K) a b :=
    le_of_not_gt fun hh => hz (hT _ _ _ (Or.inl hh))
  rw [(h.discrete _ _ _).resolve_left hz]
  refine hb.trans ?_
  rw [inv_div,div_eq_mul_inv,mul_assoc (2*D⁻¹)]
  exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (by positivity)).mpr ht') (by positivity)

end LinearCycles.Kernel.Prune
end
