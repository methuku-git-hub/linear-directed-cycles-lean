module

public import LinearCycles.ArcCount
public import LinearCycles.FrameDegree

/-! Count the activated arcs in a full row or column by the two disjoint colors. Each count has mean at most twice the degree scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable {r : ℕ} {D τ m : ℝ} {T₀ : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {x y : Draw X A}
variable (h : Frame X r K D τ m T₀ E Z) (a₀ : Rates p (joint T₀ Z o))
variable (j : V → Arc V) (hj : Function.Injective j)

omit [Fintype V] [Fintype A] in
theorem count_active (x : Draw X A) :
    ∑ b ∈ M, taken x b =
      ((observed (color X false) M (choices x)).card:ℝ) +
      ((observed (color X true) M (choices x)).card:ℝ) := by
  simp only [observed,← nsmul_one (A := ℝ),← sum_const,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold taken
  rcases h' : choices x b with _|⟨d,u,g⟩
  · simp [color]
  cases d <;> simp [color]

include hj
omit [Fintype A] in
theorem row_mean (hm : ∑ k ∈ Z, ∑ u, J (j k) u ≤ 2*m) :
    meanCount X a (Z.image j) d ≤ 2*(p*m) := by
  simp only [meanCount,expected,arcLaw_color,sum_image hj.injOn,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hm a.rate.le).trans_eq (by ring)

omit [Fintype A] in
theorem row_full (hm : ∑ k ∈ Z, ∑ u, J (j k) u ≤ 2*m)
    (he : ∀ d, ¬inaccurate X a (Z.image j) d (2*(p*m)) x) :
    ∑ k ∈ Z, taken x (j k) ≤ 5*(p*m) := by
  have hc (d) := (abs_le.mp (le_of_not_gt (he d))).2
  have hu (d) := row_mean (X := X) a d j hj hm
  have hv := count_active (Z.image j) x
  rw [sum_image hj.injOn] at hv
  linarith [hu false,hu true,hc false,hc true,
    abs_nonneg (((observed (color X true) (Z.image j) (choices x)).card:ℝ) -
      meanCount X a (Z.image j) true),
    le_of_not_gt (he true)]

theorem full_tail (hp : 0 < m) (hm : ∑ k ∈ Z, ∑ u, J (j k) u ≤ 2*m) :
    (independent (sample P a)).prob (fun x => 5*(p*m) < ∑ k ∈ Z, taken x (j k)) ≤
      4*exp (-(2*(p*m)/50000)) := by
  let bad := fun d => inaccurate X a (A := A) (Z.image j) d (2*(p*m))
  have ht (d) := color_tail P a (Z.image j) d (by have := a.rate; positivity)
    (row_mean (X := X) a d j hj hm)
  refine le_trans ?_ (((independent (sample P a)).prob_union (bad false) (bad true)).trans
    ((add_le_add (ht false) (ht true)).trans_eq (by ring)))
  apply Law.mono
  intro x
  split
  next hc =>
    have he : bad false x ∨ bad true x := by
      by_contra! hn
      exact hc.not_ge (row_full a j hj hm (by rintro (_|_); exact hn.1; exact hn.2))
    exact le_of_eq (ite_eq_left he).symm
  split <;> norm_num

end LinearCycles.Sampling
end
