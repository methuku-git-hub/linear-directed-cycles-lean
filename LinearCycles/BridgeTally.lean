module

public import LinearCycles.PassageCenters

/-! The stationary comparison for nonnegative charges on the actual retained records. The constants include conditioning on a successful exterior choice. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable (P : Paths X (two (Q K)) A)
variable (h : Frame X r K D τ m T E Z) (he : ∀ u j v, P.rejected u j v → T u j v = 0)
  (hf : ∀ z, 0 ≤ f z)

def bridgeCost (T : Triple V) (f : A → ℝ) : Triple V :=
  fun u j v => if T u j v = 0 then 0 else (P.bridge u v).mean (Paths.extend f)

include hf
theorem expected_nn (u v : V) : 0 ≤ (P.bridge u v).mean (Paths.extend f) := by
  rw [P.bridge_mean]
  exact div_nonneg (P.measure_nn hf _ _) (P.total_nn _ _)

theorem bridge_nonneg (T : Triple V) (u j v : V) : 0 ≤ bridgeCost P T f u j v := by
  unfold bridgeCost
  split
  · exact le_rfl
  exact expected_nn P hf u v

include h he
theorem bridge_pair (u v : V) :
    ∑ j ∈ Z, left (share T Z) u j * right (share T Z) j v * bridgeCost P T f u j v ≤
      16*m * P.measure f u v := by
  have hm := h.hb
  by_cases hh : ∀ j ∈ Z, T u j v = 0
  · rw [sum_eq_zero (fun j hj => by simp [bridgeCost,hh j hj])]
    exact mul_nonneg (by positivity) (P.measure_nn hf _ _)
  push Not at hh
  obtain ⟨j,_,hj⟩ := hh
  let c := (P.bridge u v).mean (Paths.extend f)
  have hc : 0 ≤ c := expected_nn P hf _ _
  calc
    _ ≤ ∑ j ∈ Z, 4*m^2 * T u j v * c := by
      refine sum_le_sum fun j _ => ?_
      by_cases hz : T u j v = 0
      · simp [bridgeCost,hz]
      rw [bridgeCost,ite_eq_right hz,(h.pr.discrete _ _ _).resolve_left hz]
      apply mul_le_mul_of_nonneg_right _ hc
      have hq := (Q_stochastic h.st).nonneg u j
      exact (mul_le_mul (h.marginal_cap u j).1 (h.marginal_cap j v).2 (h.right0 _ _)
        (by positivity)).trans_eq (by ring)
    _ = 4*m * (m * ∑ j ∈ Z, T u j v) * c := by
      rw [← Finset.sum_mul,← Finset.mul_sum]; ring
    _ ≤ 4*m*(2 * two (Q K) u v) * c := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.center_sum u v) (by positivity)) hc
    _ ≤ _ := by
      have ht : two (Q K) u v * c ≤ 2*P.measure f u v :=
        P.bridge_cost (possible P h he hj).2 hf
      linarith only [mul_le_mul_of_nonneg_left ht hm.le]

theorem bridge_tally (h₀ : ∀ q, ¬Legal Z (arcWeight T Z o) q → g q = 0)
    (hc : ∀ q, g q ≤ tally p (joint T Z o) (bridgeCost P T f) q) :
    ∑ q, g q ≤ 64*p^2*m * P.bill f := by
  refine le_trans (bound_all (h.marginals o) h₀ (bridge_nonneg P hf T) hc
    (M := 16*m*P.bill f) ?_) (le_of_eq (by ring))
  unfold Paths.bill
  simp_rw [Finset.mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => bridge_pair P h he hf _ _

theorem divided_tally (hp : 0 < p) (h₀ : ∀ q, ¬Legal Z (arcWeight T Z o) q → g q = 0)
    (hc : ∀ q, g q ≤ tally p (joint T Z o) (bridgeCost P T f) q) :
    (∑ q, g q)/(p*m) ≤ 64*p * P.bill f := by
  have hb := h.hb
  rw [div_le_iff₀ (by positivity)]
  exact (bridge_tally P h he hf h₀ hc).trans_eq (by ring)

end LinearCycles.Sampling
end
