module

public import LinearCycles.PrincipalBounds

/-! The sum of the round intensities is small uniformly up to the first exit. The comparison constant is fixed before the initial density. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}
variable {D : Lists I V Ω} {i j : I} {v z : V} {s t : State I V Ω}
    {T : I → V → ℝ} {τ : I → ℝ} {c ε u : ℝ} {g : Gauge V}

theorem elapsed_step (N : ℕ) (p c : ℝ) (k : ℕ) :
    elapsed N p c (k+1) = elapsed N p c k + theta N p c k := sum_range_succ _ _

theorem elapsed_eq (N : ℕ) (p c : ℝ) (k : ℕ) :
    elapsed N p c k = 6*c*(∑ j ∈ range k, p*phase N p j) + k*p*dust N := by
  unfold elapsed theta
  simp only [mul_add,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Finset.mul_sum]
  rw [mul_assoc (k:ℝ)]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)

theorem Window.elapsed_nn (h : Window N p c ε) (k : ℕ) :
    0 ≤ elapsed N p c k := sum_nonneg fun j _ => h.theta_nn j

theorem Window.elapsed_bound (h : Window N p c ε) (hk : goal N/2 ≤ phase N p k) :
    elapsed N p c k ≤ 12*c + 22*log N*dust N := by
  rw [elapsed_eq]
  have hu : ∑ j ∈ range k, p*phase N p j ≤ 2 :=
    (h.clock.integral k).trans (by linarith only [(h.phase_range k).1])
  have hc := h.nn
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (h.clock.duration hk)
    (by unfold dust; positivity))
  linarith only [mul_le_mul_of_nonneg_left hu hc]

theorem elapsed_small (M : ℝ) (hm : 0 < M) :
    ∀ᶠ N in atTop, ∀ p c ε, Window N p c ε → 12*M*c ≤ 1/64 →
      ∀ k, goal N/2 ≤ phase N p k → M * elapsed N p c k ≤ 1/32 := by
  filter_upwards [log_compare (64*M*22) (by positivity)
    (by norm_num : -(3:ℝ)/10000 < 0)] with N hn
  intro p c ε h hc k hk
  rw [rpow_zero] at hn
  refine (mul_le_mul_of_nonneg_left (h.elapsed_bound hk) hm.le).trans ?_
  unfold dust
  linarith only [hn,hc]

end Lists

end LinearCycles.ListChoice
end
