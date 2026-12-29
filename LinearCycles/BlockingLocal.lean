module

public import LinearCycles.BlockingDraw

/-! The incident sum at a family consists of the witnesses targeting it and those naming it as an outside blocker. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

variable (P : ∀ i, Law (Ω i)) (B : ∀ i j, Ω j → Ω i → Prop)
    (hB : ∀ i q a, ¬ B i i q a)

structure Budget (P : ∀ i, Law (Ω i)) (B : ∀ i j, Ω j → Ω i → Prop)
    (k : ℕ) (b μ r M : ℝ) : Prop where
  nn : 0 ≤ b
  positive : 0 ≤ r
  limit : μ + k*b ≤ r
  bound : ∀ i j u, load P B k i j u ≤ b
  target : ∀ i, averageLoad (batch P k) (load P B k i) ≤ μ
  outside : ∀ j, ∑ i, (batch P k j).mean (load P B k i j) ≤ M
  cost : (k+1:ℝ) * (r^k + k*(M*r^(k-1))) ≤ 1/48


def risk (k : ℕ) (e : I × (Fin k → I)) := tupleRisk (batch P k) (load P B k e.1) e.2

omit [Fintype I] [DecidableEq I] in
theorem load_nn (k : ℕ) (i j : I) (u : Fin k → Ω j) : 0 ≤ load P B k i j u :=
  ((P i).prob_range _).1

theorem risk_nn (k : ℕ) (e : I × (Fin k → I)) : 0 ≤ risk P B k e :=
  Law.ge_zero _ fun _ => prod_nonneg fun _ _ => load_nn _ _ _ _ _ _

theorem scope_bound (p : I × (Fin k → I) → ℝ) (hp : ∀ e, 0 ≤ p e) (j : I) :
    (∑ e with j ∈ scope e, p e) ≤ (∑ t, p (j,t)) + ∑ i, ∑ t with j ∈ sources t, p (i,t) := by
  rw [sum_filter,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ t, ((if i = j then p (i,t) else 0) +
        if j ∈ sources t then p (i,t) else 0) := by
      refine sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
      by_cases hi : i = j <;> by_cases ht : j ∈ sources t <;>
        simp [scope,hi,ht,hp,eq_comm (a := j) (b := i)]
    _ = _ := by
      simp only [sum_add_distrib,sum_filter]
      congr 1
      rw [sum_comm]
      simp

variable {P B} (h : Budget P B (n+1) b μ r M)
include h

theorem Budget.incidence (j : I) :
    (∑ e with j ∈ scope e, risk P B (n+1) e) ≤ r^(n+1) + (n+1:ℝ) * (M*r^n) := by
  refine (scope_bound _ (risk_nn P B _) j).trans (add_le_add
    (risk_sum (k := n+1) (batch P (n+1)) (load P B (n+1) j)
      (load_nn P B (n+1) j) (h.bound j) h.nn (h.target j) h.limit h.positive) ?_)
  refine (sum_le_sum (fun i _ => risk_touch (n := n) (batch P (n+1)) (load P B (n+1) i)
    (load_nn P B (n+1) i) (h.bound i) h.nn
    (h.target i) h.limit h.positive rfl j)).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.outside j) (pow_nonneg h.positive _))
    (by positivity)

theorem Budget.sample (hB : ∀ i q a, ¬ B i i q a) :
    ∃ x, (independent (batch P (n+1))).mass x ≠ 0 ∧ ∀ e, ¬bad B (n+1) e x := by
  have hM : 0 ≤ M ∨ IsEmpty I := by
    rcases isEmpty_or_nonempty I with h₀|h₀
    · exact .inr h₀
    exact .inl ((sum_nonneg fun i _ => Law.ge_zero _ (load_nn P B (n+1) i h₀.some)).trans
      (h.outside h₀.some))
  rcases hM with hM|hM
  · refine choose_by_incidence (batch P (n+1)) (bad B _) scope (risk P B _)
      (reads_bad P B) (fun e => (bad_prob P B hB e.1 e.2).le) (fun _ => insert_nonempty _ _)
      (k := n+1+1) ?_ h.incidence ?_ ?_
    · exact fun e => (card_insert_le _ _).trans (Nat.add_le_add_right (sources_size _) _)
    · have := h.positive
      positivity
    simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using h.cost
  obtain ⟨x,hx⟩ := positive_atom (independent (batch P (n+1)))
  exact ⟨x,hx,fun e => isEmptyElim e.1⟩

end LinearCycles.ListChoice
end
