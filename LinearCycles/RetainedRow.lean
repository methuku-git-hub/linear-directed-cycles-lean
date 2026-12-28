module

public import LinearCycles.SubwordSupport

/-! Normalized intermediate endpoint laws at lengths where the retained
mass is positive. Their probabilities are bounded above by provisional ones times two. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Kernel Real
variable {X : Digraph V} {e : V} {ε : ℝ}

def saved (m : ℕ) (v : V) := D.entry m v / D.sigma m

def transition (ht : VertexTransitive X) (e : V) (m : ℕ) (a b : V) :=
  D.moveRow ht e m a b / D.sigma m

theorem transition_st (ht : VertexTransitive X) (hf : D.Framed X e) (hp : 0 < D.sigma n) :
    Stochastic X (D.transition ht e n) := by
  refine ⟨fun _ _ => div_nonneg (D.entry_nonneg _ _) hp.le,?_,?_,?_⟩
  · intro a
    unfold transition moveRow
    rw [← sum_div]
    exact (congrArg (· / D.sigma n) ((Fintype.sum_equiv
      ((shift ht e a)⁻¹ : automorphismGroup X).val _ (D.entry n)
      (fun _ => rfl)).trans (D.entry_sum _))).trans (div_self hp.ne')
  · intro b
    unfold transition
    rw [← sum_div,hf.col ht,div_self hp.ne']
  · intro g a b
    unfold transition
    rw [hf.inv ht _ g]

omit [Fintype V] in
theorem saved_at (ht : VertexTransitive X) (hf : D.Framed X e) (g : automorphismGroup X)
    (v : V) : D.transition ht e n (g • e) (g • v) = D.saved n v := by
  rw [transition,hf.move_row ht,saved]

omit [Fintype V] in
theorem entry_upper (hn : 0 < n) (v : V) :
    D.entry n v ≤ avg D.law n (fun x => if D.last x = v then D.pre D.test x else 0) := by
  apply avg_mono
  intro x hx
  unfold atEnd
  split
  · exact D.pre_upper (by omega)
  exact le_rfl

omit [Fintype V] in
theorem saved_upper (hk : 2 ≤ k) (hk' : k < n) (hb : D.Before ε n)
    (he : ε ≤ 1/2) (v : V) : D.saved k v ≤ 2 * D.observed D.test k v := by
  obtain ⟨hp,hj⟩ := hb k hk'
  have h₁ : D.sigma k ≤ D.provisional k :=
    avg_mono D.law fun x hx => D.pre_upper (by omega)
  have h₂ : D.provisional k ≤ 2 * D.sigma k :=
    (D.prior_upper (by decide : 0 < 1) (by omega : 1 < k)).trans
      (isolate D.law D.test_unit he hj (by omega : 1 ≤ k))
  have h₃ := D.entry_upper (show 0 < k by omega) v
  unfold observed saved
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hp (hp.trans_le h₁)).mpr
  exact (mul_le_mul_of_nonneg_left h₂ (D.entry_nonneg _ _)).trans (by
    linarith [mul_le_mul_of_nonneg_right h₃ hp.le])

omit [Fintype V] in
theorem score_floor (hb : D.Before ε n) (he : ε ≤ 1/2)
    {y : List A} (hy : 2 ≤ y.length) (hk : y.length < n) (hw : weight D.test y ≠ 0)
    (hp : 0 < D.entry y.length (D.last y)) :
    -log 2 ≤ -log (D.saved y.length (D.last y)) + D.tax y - D.score y.length := by
  have hu := D.observed_small (t := D.tax y) (by omega : 0 < y.length) (by simpa [cheap] using hw)
  have hh := (D.saved_upper hy hk hb he (D.last y)).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hv := log_le_log (div_pos hp (hb y.length hk).1) hh
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hv
  unfold saved
  linarith

end LinearCycles.Intervals.Model
end
