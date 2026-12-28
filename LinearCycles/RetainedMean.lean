module

public import LinearCycles.TerminalBlock

/-! Expectations of nonnegative word tests under the normalized restricted law. All uses as a probability law require positive survival mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {F G : List A → ℝ} {c d ε : ℝ} {m : ℕ}

def keptAvg (n : ℕ) (F : List A → ℝ) :=
  avg D.law n (fun x => weight D.test x * F x) / D.sigma n

omit [Fintype V] in
theorem kept_nn (n : ℕ) (hf : ∀ x, 0 ≤ F x) : 0 ≤ D.keptAvg n F :=
  div_nonneg (avg_nonneg _ fun _ _ => mul_nonneg (weight_mem D.test_unit _).1 (hf _))
    (total_nonneg _ D.test_unit _)

omit [Fintype V] in
theorem kept_mono (h : ∀ x, x.length = n → F x ≤ G x) : D.keptAvg n F ≤ D.keptAvg n G :=
  div_le_div_of_nonneg_right (avg_mono _ fun _ hx =>
    mul_le_mul_of_nonneg_left (h _ hx) (weight_mem D.test_unit _).1)
    (total_nonneg _ D.test_unit _)

omit [Fintype V] in
theorem kept_congr (h : ∀ x, x.length = n → F x = G x) : D.keptAvg n F = D.keptAvg n G :=
  le_antisymm (D.kept_mono fun _ hx => (h _ hx).le) (D.kept_mono fun _ hx => (h _ hx).ge)

omit [Fintype V] in
theorem kept_const (hp : 0 < D.sigma n) (c : ℝ) : D.keptAvg n (fun _ => c) = c := by
  simp only [keptAvg]
  rw [avg_scale_right]
  exact (mul_div_cancel_left₀ c hp.ne')

omit [Fintype V] in
theorem kept_scale (n : ℕ) (c : ℝ) (F : List A → ℝ) :
    D.keptAvg n (fun x => c * F x) = c * D.keptAvg n F := by
  simp only [keptAvg,mul_left_comm (weight D.test _) c,avg_scale,mul_div_assoc]

omit [Fintype V] in
theorem kept_sum {I : Type} (n : ℕ) (s : Finset I) (F : I → List A → ℝ) :
    D.keptAvg n (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, D.keptAvg n (F i) := by
  simp only [keptAvg,Finset.mul_sum]
  rw [avg_sum _ _ _ (fun i x => weight D.test x * F i x),sum_div]

omit [Fintype V] in
theorem kept_pair (a b : ℕ) (F : List A → List A → ℝ) :
    D.keptAvg a (fun x => D.keptAvg b (F x)) =
      avg D.law a (fun x => weight D.test x * avg D.law b
        (fun y => weight D.test y * F x y)) / (D.sigma a * D.sigma b) := by
  simp only [keptAvg,← mul_div_assoc]
  simp only [div_eq_mul_inv]
  rw [avg_scale_right, mul_inv, mul_assoc,mul_comm (D.sigma b)⁻¹]

omit [Fintype V] in
theorem kept_split (hb : D.Before ε n) (he : ε ≤ 1/2) (hk : k+m < n)
    (hf : ∀ x, 0 ≤ F x) :
    D.keptAvg (k+m) F ≤ 2 * D.keptAvg k (fun x => D.keptAvg m (fun y => F (x++y))) := by
  have hp := (hb _ hk).1
  have ha := (hb k (by omega)).1
  have hm := (hb m (by omega)).1
  have hh := isolate D.law D.test_unit he (hb _ hk).2 (by omega : k ≤ k+m)
  rw [Nat.add_sub_cancel_left] at hh
  change D.sigma k * D.sigma m ≤ 2*D.sigma (k+m) at hh
  rw [D.kept_pair,keptAvg,avg_append,← mul_div_assoc,div_le_div_iff₀ hp (mul_pos ha hm)]
  have hn := avg_nonneg D.law (n := k) (f := fun x => avg D.law m (fun y =>
    insertTest D.test F (x++y))) (fun _ _ => avg_nonneg _ fun _ _ =>
      mul_nonneg (weight_mem D.test_unit _).1 (hf _))
  refine le_trans (mul_le_mul_of_nonneg_left hh hn) ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (avg_mono _ ?_) (by norm_num)) hp.le
  intro x _
  rw [← avg_scale]
  refine avg_mono _ fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (D.append_upper x y) (hf _)

end LinearCycles.Intervals.Model
end
