module

public import LinearCycles.WordProbability

/-! Exposing a nonempty stretch at each end of a terminal word. Keep all three words in the test so that changes of frame can depend on the first two. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {i j : ℕ} {F : List A → ℝ}

omit [Fintype V] in
theorem denormalize (hp : 0 < D.sigma n) (F : List A → ℝ) :
    D.keptAvg n F * D.sigma n = avg D.law n (fun x => weight D.test x * F x) :=
  div_mul_cancel₀ _ hp.ne'

omit [Fintype V] in
theorem three_mass (hi : 0 < D.sigma i) (hk : 0 < D.sigma k) (hj : 0 < D.sigma j)
    (F : List A → List A → List A → ℝ) :
    (D.keptAvg i fun x => D.keptAvg k fun y => D.keptAvg j (F x y)) *
      (D.sigma i * D.sigma k * D.sigma j) =
    avg D.law i (fun x => avg D.law k (fun y => avg D.law j (fun z =>
      weight D.test x * weight D.test y * weight D.test z * F x y z))) := by
  rw [← mul_assoc,← mul_assoc,D.denormalize hi,← avg_scale_right,← avg_scale_right]
  apply avg_congr
  intro x _
  rw [mul_assoc _ _ (D.sigma k),D.denormalize hk,mul_assoc,← avg_scale_right,← avg_scale]
  apply avg_congr
  intro y _
  rw [mul_assoc,D.denormalize hj,← avg_scale,← avg_scale]
  exact avg_congr _ fun z _ => by ring

omit [Fintype V] in
theorem split_terminal (h : i+k+j = n) (hi : 0 < i) (hk : 0 < k)
    (hd : 0 < D.removed n)
    (h₁ : 0 < D.sigma i) (h₂ : 0 < D.sigma k) (h₃ : 0 < D.sigma j)
    (hf : ∀ x, 0 ≤ F x) :
    (D.terminalLaw n).mean (fun z => F (List.ofFn z)) * D.removed n ≤
      (D.keptAvg i fun x => D.keptAvg k fun y => D.keptAvg j (fun z => F (x++y++z))) *
        (D.sigma i * D.sigma k * D.sigma j) := by
  have hh : (D.terminalLaw n).mean (fun z => F (List.ofFn z)) * D.removed n =
      avg D.law n (fun x => D.reject x * F x) := by
    simp only [Law.mean,avg,D.terminal_density (by omega : 0 < n) hd,Finset.sum_mul,
      div_mul_eq_mul_div,div_mul_cancel₀ _ hd.ne',mul_assoc]
  rw [hh,← h,avg_append,avg_append,D.three_mass h₁ h₂ h₃ (fun x y z => F (x++y++z))]
  apply avg_mono
  intro x hx
  apply avg_mono
  intro y hy
  apply avg_mono
  intro z hz
  have he := D.terminal_three hi (show i < i+k by omega) (show i+k ≤ n by omega)
    (by simp only [List.length_append,hx,hy,hz,h] : (x++y++z).length = n)
  rw [← h,← hx,← hy,← hz] at he
  simp only [part,← List.length_append,List.take_length,List.take_left,List.drop_zero,
    List.drop_left,List.take_append_of_le_length (show x.length ≤ (x++y).length by simp)] at he
  exact mul_le_mul_of_nonneg_right he (hf _)

end LinearCycles.Intervals.Model
end
