module

public import LinearCycles.RetainedMean
public import LinearCycles.Crossing

/-! Elementary calculus of retained means, including restriction to positive-mass words. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {F G : List A → ℝ} {c d ε : ℝ} {m : ℕ}

omit [Fintype V] in
theorem kept_plus (n : ℕ) (F G : List A → ℝ) :
    D.keptAvg n (fun x => F x + G x) = D.keptAvg n F + D.keptAvg n G := by
  simp only [keptAvg,mul_add,avg,Law.plus,add_div]

omit [Fintype V] in
theorem kept_right (n : ℕ) (c : ℝ) (F : List A → ℝ) :
    D.keptAvg n (fun x => F x*c) = D.keptAvg n F*c := by
  simp only [mul_comm _ c,D.kept_scale]

omit [Fintype V] in
theorem kept_le (hp : 0 < D.sigma n) (hf : ∀ x, x.length = n → F x ≤ c) :
    D.keptAvg n F ≤ c :=
  (D.kept_mono (G := fun _ => c) hf).trans_eq (D.kept_const hp _)

def Possible (x : List A) := 0 < weight D.test x ∧ ∀ a ∈ x, D.law.mass a ≠ 0

omit [Fintype V] in
theorem kept_support (h : ∀ x, x.length = n → D.Possible x → F x ≤ G x) :
    D.keptAvg n F ≤ D.keptAvg n G := by
  apply div_le_div_of_nonneg_right _ (total_nonneg _ D.test_unit _)
  refine Law.mono_support _ fun x hx => ?_
  have hv : ∀ a ∈ List.ofFn x, D.law.mass a ≠ 0 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact fun hz => hx (prod_eq_zero (mem_univ i) hz)
  rcases (weight_mem D.test_unit (List.ofFn x)).1.eq_or_lt with hw|hw
  · simp only [← hw,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (h _ List.length_ofFn ⟨hw,hv⟩) hw.le

omit [Fintype V] in
theorem kept_zero (n : ℕ) : D.keptAvg n (fun _ => 0) = 0 := by
  simp only [keptAvg,mul_zero,avg_const,zero_div]

omit [Fintype V] in
theorem kept_split_at (hb : D.Before ε n) (he : ε ≤ 1/2) (hk : k < n) (hm : m ≤ k)
    (hf : ∀ x, 0 ≤ F x) :
    D.keptAvg k F ≤ 2 * D.keptAvg (k-m) (fun x => D.keptAvg m (fun y => F (x++y))) := by
  simpa only [Nat.sub_add_cancel hm] using D.kept_split (k := k-m) (m := m) hb he (by omega) hf

end LinearCycles.Intervals.Model
end
