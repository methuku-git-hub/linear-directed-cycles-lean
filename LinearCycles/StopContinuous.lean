module

public import LinearCycles.Hazard
public import LinearCycles.InformationLoss

/-! Vanishing survival probabilities control all later contributions.
Only lengths of positive stopping mass require continuous conditional laws. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Restriction
open DirectedCycles Finset Real
open scoped Classical

variable {a b p : ℝ}

open Filter Topology
variable {W : Type} [TopologicalSpace W] {s : Set W}

theorem dilute {F G : W → ℝ} (hf : ContinuousOn F s)
    (hg : ∀ w ∈ s, 0 ≤ G w ∧ G w ≤ 1)
    (hc : ∀ w ∈ s, F w ≠ 0 → ContinuousWithinAt G s w) :
    ContinuousOn (fun w => F w * G w) s := by
  intro w hw
  by_cases h : F w = 0
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hf w hw) ε hε,self_mem_nhdsWithin] with v hv hs
    rw [h,zero_mul,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (hg v hs).1]
    rw [h,Real.dist_eq,sub_zero] at hv
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg v hs).2).trans_lt hv
  exact (hf w hw).mul (hc w hw h)

variable {h : W → ℕ → ℝ} (hh : ∀ w ∈ s, ∀ i, 0 ≤ h w i ∧ h w i ≤ 1)
  (hc : ∀ w ∈ s, ∀ i, survival (h w) i ≠ 0 →
    ContinuousWithinAt (fun q => h q i) s w)
include hh hc

theorem survival_cont (i : ℕ) : ContinuousOn (fun w => survival (h w) i) s := by
  induction i with
  | zero => simp_rw [survive_zero]; exact continuousOn_const
  | succ n ih =>
    simp_rw [survive_next]
    exact dilute ih (fun w hw => ⟨sub_nonneg.mpr (hh w hw n).2,sub_le_self _ (hh w hw n).1⟩)
      (fun w hw he => continuousWithinAt_const.sub (hc w hw n he))

theorem stop_cont (i : ℕ) : ContinuousOn (fun w => stop (h w) i) s :=
  dilute (survival_cont hh hc i) (fun w hw => hh w hw i) (fun w hw => hc w hw i)

theorem terminal_cont {A : W → ℕ → ℝ} (i : ℕ)
    (hA : ∀ w ∈ s, 0 ≤ A w i ∧ A w i ≤ 1)
    (ha : ∀ w ∈ s, stop (h w) i ≠ 0 → ContinuousWithinAt (fun q => A q i) s w) :
    ContinuousOn (fun w => stop (h w) i * A w i) s :=
  dilute (stop_cont hh hc i) hA ha

omit hh hc
open Info
variable {Ω V : Type} [Fintype Ω] [Fintype V] {P : W → Law Ω} {F : Ω → V} {τ : Ω → ℝ}
    {f : ℝ} {w : W}

theorem continuousWithinAt_finsetSum {I : Type} (t : Finset I) {G : I → W → ℝ}
    (hh : ∀ i ∈ t, ContinuousWithinAt (G i) s w) :
    ContinuousWithinAt (fun q => ∑ i ∈ t, G i q) s w :=
  tendsto_finsetSum t hh

theorem observation_cont (hp : ∀ x, ContinuousWithinAt (fun q => (P q).mass x) s w) (v : V) :
    ContinuousWithinAt (fun q => (push (P q) F).mass v) s w := by
  simp only [push]
  apply continuousWithinAt_finsetSum
  intro x _
  by_cases he : F x = v
  · simpa [he] using hp x
  simp [he,continuousWithinAt_const]

theorem retain_cont (hp : ∀ x, ContinuousWithinAt (fun q => (P q).mass x) s w) (x : Ω) :
    ContinuousWithinAt (fun q => retain (P q) F τ f x) s w :=
  (screen_continuous _ _).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_const.mul (observation_cont hp (F x)))

theorem loss_cont (hp : ∀ x, ContinuousWithinAt (fun q => (P q).mass x) s w) :
    ContinuousWithinAt (fun q => loss (P q) F τ f) s w :=
  continuousWithinAt_const.sub (continuousWithinAt_finsetSum _ fun x _ =>
    (hp x).mul (retain_cont hp x))

end LinearCycles.Restriction
end
