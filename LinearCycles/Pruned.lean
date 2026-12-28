module

public import LinearCycles.StepMass

/-! The invariant pruned measure of triples. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel.Prune
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K : Kernel V}
  {U : Triple V} {τ : ℝ} {M N : Mask V}

/-- The Boolean relation R records removed steps. -/
structure Pruned (X : Digraph V) (K : Kernel V) (τ : ℝ)
    (T : Triple V) (R : Digraph V) : Prop where
  inv : Sym3 X T
  inv_steps : ∀ g : Automorphism X, ∀ a b, R (g.toEquiv a) (g.toEquiv b) ↔ R a b
  nonneg : ∀ a v b, 0 ≤ T a v b
  discrete : ∀ a v b, T a v b = 0 ∨ T a v b = K a v*K v b
  pair : ∀ a b, outer T a b = 0 ∨ τ^4 * two K a b ≤ outer T a b
  loss : ∀ a, (∑ v, if R a v then K a v else 0) ≤ 8 * τ^3 ∧
    (∑ v, if R v a then K v a else 0) ≤ 8 * τ^3
  removed : ∀ a v, R a v → left T a v = 0 ∧ right T a v = 0
  kept : ∀ a v, ¬R a v → (1-τ)*K a v ≤ left T a v ∧ (1-τ)*K a v ≤ right T a v
  mass : ∀ a, 1-2*τ ≤ row (outer T) a

theorem prune (ht : VertexTransitive X) (hk : Stochastic X K) (hu : Sym3 X U)
    (h : ∀ a v b, U a v b = 0 ∨ U a v b = K a v * K v b)
    (hl : ∀ a, 1 - row (outer U) a ≤ τ^4) (hp : 0 < τ) (hs : τ ≤ 1/4) :
    ∃ T R, Pruned X K τ T R ∧ T ≤ U := by
  have h₀ (a v b : V) : 0 ≤ U a v b := by
    rcases h a v b with e | e
    · exact e.ge
    exact (mul_nonneg (hk.nonneg a v) (hk.nonneg v b)).trans_eq e.symm
  have hf : U ≤ full K := by
    intro a v b
    rcases h a v b with e | e
    · rw [e]; exact mul_nonneg (hk.nonneg _ _) (hk.nonneg _ _)
    exact e.le
  obtain ⟨M,hv,hstable⟩ := stable hk hu h₀ τ
  let A := available U M
  let T := keep K τ A
  let R := bad K τ A
  have hb := removed_bound ht hk hu h₀ hf hv hl hp
  have hd : 8*τ^3 ≤ τ/2 := by
    have h₂ : τ^2 ≤ 1/16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le]
  have ha : A ≤ full K := (avail_le h₀ M).trans hf
  have hkept (a v : V) (e : ¬ R a v) :
      (1-τ)*K a v ≤ left T a v ∧ (1-τ)*K a v ≤ right T a v :=
    ⟨left_keep hk ha _ _ e ((hb v).1.trans hd),right_keep hk ha _ _ e ((hb a).2.trans hd)⟩
  have ht₀ (a v b : V) : T a v b = 0 ∨ T a v b = U a v b := by
    unfold T keep A available
    split_ifs <;> simp
  have hpos (a v b : V) : 0 ≤ T a v b :=
    (ht₀ a v b).elim (fun e => e.ge) fun e => (h₀ a v b).trans_eq e.symm
  refine ⟨T,R,⟨keep_sym hk (avail_sym hu hv.inv),bad_sym hk (avail_sym hu hv.inv),
    hpos,?_,hstable,hb,?_,hkept,?_⟩,?_⟩
  · intro a v b
    rcases ht₀ a v b with e|e
    · exact Or.inl e
    rw [e]; exact h a v b
  · intro a v e
    change bad K τ A a v at e
    simp [left,right,T,keep,blocked,e]
  · intro a
    have he (v : V) : (1-τ)*K a v ≤ left T a v + removed K τ A a v := by
      by_cases e : R a v
      · rw [removed,ite_eq_left e]
        have hnn : 0 ≤ left T a v := sum_nonneg (fun b _ => hpos _ _ _)
        nlinarith [mul_nonneg hp.le (hk.nonneg a v)]
      rw [removed,ite_eq_right e,add_zero]
      exact (hkept a v e).1
    have hsum := sum_le_sum (s := univ) fun v _ => he v
    rw [← Finset.mul_sum,hk.row,mul_one,sum_add_distrib] at hsum
    change 1-τ ≤ row (left T) a + row (removed K τ A) a at hsum
    rw [left_outer] at hsum
    have hsmall : row (removed K τ A) a ≤ τ/2 := (hb a).1.trans hd
    linarith
  intro a v b
  rcases ht₀ a v b with e|e
  · rw [e]; exact h₀ a v b
  exact e.le

end LinearCycles.Kernel.Prune
end
