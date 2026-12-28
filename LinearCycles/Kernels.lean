module

public import LinearCycles.Slow

/-! Invariant transition laws and the conditional middle-vertex test.
All probabilities in this file are finite sums, for a specified start. -/

@[expose] public section
open DirectedCycles Real
open scoped Classical
namespace LinearCycles
variable {V : Type} [Fintype V] {X : Digraph V}
abbrev Kernel (V : Type) := V → V → ℝ

namespace Kernel
noncomputable def two (K : Kernel V) (a b : V) : ℝ :=
  ∑ v, K a v * K v b

noncomputable def variation (K : Kernel V) (a b : V) : ℝ :=
  ∑ z, |K a z - K b z|

/-- Conditional probability of failure over the two steps, given only the start. -/
noncomputable def badMiddle (K : Kernel V) (D : ℝ) (a : V) : ℝ :=
  ∑ b, ∑ v, if K a v * K v b > D⁻¹ * two K a b then K a v * K v b else 0

structure Stochastic (X : Digraph V) (K : Kernel V) : Prop where
  nonneg : ∀ a b, 0 ≤ K a b
  row : ∀ a, ∑ v, K a v = 1
  col : ∀ b, ∑ v, K v b = 1
  inv : ∀ g : Automorphism X, ∀ a b, K (g.toEquiv a) (g.toEquiv b) = K a b

variable {K : Kernel V}

theorem contract (hk : Stochastic X K) (a b : V) :
    variation (two K) a b ≤ variation K a b := by
  unfold variation two
  calc
    _ ≤ ∑ z, ∑ v, |K a v - K b v| * K v z := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      exact Finset.sum_le_sum (fun v _ => by rw [abs_mul, abs_of_nonneg (hk.nonneg v z)])
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,hk.row,mul_one]

/-- A counting estimate that avoids division by a zero endpoint probability. -/
theorem rare_middle (hk : Stochastic X K) (a : V) (S : Finset V)
    (hs : ∀ v b, K a v ≠ 0 → K v b ≠ 0 → b ∈ S)
    {D p : ℝ} (hd : 0 < D) (hp : 0 ≤ p) (hm : ∀ i j, K i j ≤ p) :
    badMiddle K D a ≤ S.card * (D * p^2) := by
  let w := fun b v => if K a v * K v b > D⁻¹ * two K a b then K a v * K v b else 0
  change ∑ b, ∑ v, w b v ≤ _
  have hz : ∀ b v, w b v ≤ K a v * K v b := by
    intro b v
    unfold w
    split
    · exact le_rfl
    · exact mul_nonneg (hk.nonneg _ _) (hk.nonneg _ _)
  have hb : ∀ b, (∑ v, w b v) ≤ two K a b := fun b =>
    Finset.sum_le_sum (fun v _ => hz b v)
  calc
    _ = ∑ b ∈ S, ∑ v, w b v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hn
      apply Finset.sum_eq_zero
      intro v _
      have he : K a v * K v b = 0 := by
        by_cases h : K a v = 0
        · rw [h,zero_mul]
        rw [show K v b = 0 from Classical.byContradiction (fun h' => hn (hs v b h h')),mul_zero]
      unfold w
      split <;> simp [he]
    _ ≤ ∑ _b ∈ S, D * p^2 := by
      apply Finset.sum_le_sum
      intro b _
      by_cases h : two K a b ≤ D * p^2
      · exact (hb b).trans h
      have hh : ∑ v, w b v = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        apply ite_eq_right
        apply not_lt_of_ge
        apply (le_inv_mul_iff₀ hd).mpr
        exact le_trans (mul_le_mul_of_nonneg_left
          (by rw [sq]; exact mul_le_mul (hm a v) (hm v b) (hk.nonneg _ _) hp) hd.le)
          (le_of_not_ge h)
      rw [hh]
      positivity
    _ = _ := by simp

end Kernel

noncomputable def uniformBall (X : Digraph V) (e : V) (r : ℕ) : Kernel V :=
  fun a b => if b ∈ ball X r a then ((ball X r e).card : ℝ)⁻¹ else 0

theorem positive_ball (X : Digraph V) (r : ℕ) (e : V) : 0 < ((ball X r e).card : ℝ) := by
  rw [card_ball]
  exact_mod_cast (relationBall_card_bounds X e r).1

theorem uniform_law (ht : VertexTransitive X) (r : ℕ) (e : V) :
    Kernel.Stochastic X (uniformBall X e r) := by
  have hp := positive_ball X r e
  constructor
  · intro a b
    unfold uniformBall
    split <;> positivity
  · intro a
    unfold uniformBall
    rw [← Finset.sum_filter,show (Finset.univ.filter fun v => v ∈ ball X r a) =
      ball X r a by ext; simp, Finset.sum_const, nsmul_eq_mul, ball_rows ht r a e]
    exact mul_inv_cancel₀ hp.ne'
  · intro b
    unfold uniformBall
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,ball_cols ht r e b]
    exact mul_inv_cancel₀ hp.ne'
  · intro g a b
    simp only [uniformBall,ball_map]

theorem uniform_bound (X : Digraph V) (e : V) (r : ℕ) (x y : V) :
    uniformBall X e r x y ≤ ((ball X r e).card : ℝ)⁻¹ := by
  unfold uniformBall
  split <;> first | exact le_rfl | positivity

theorem uniform_variation (ht : VertexTransitive X) (e : V) (r : ℕ) {x y : V} (hxy : X x y) :
    Kernel.variation (uniformBall X e r) x y ≤
      2 * (((ball X (r+1) e).card:ℝ) - (ball X r e).card) * ((ball X r e).card:ℝ)⁻¹ := by
  let p := ((ball X r e).card:ℝ)⁻¹
  let S := ball X r x \ ball X r y
  let T := ball X r y \ ball X r x
  have hp : 0 ≤ p := by unfold p; positivity
  have he : ∀ z, |uniformBall X e r x z - uniformBall X e r y z| =
      (if z ∈ S then p else 0) + (if z ∈ T then p else 0) := by
    intro z
    unfold uniformBall
    by_cases h : z ∈ ball X r x <;> by_cases k : z ∈ ball X r y <;>
      simp only [S,T,Finset.mem_sdiff,h,k,show ((ball X r e).card:ℝ)⁻¹ = p from rfl] <;>
      simp [abs_of_nonneg hp]
  unfold Kernel.variation
  simp_rw [he]
  have hf : ∀ A : Finset V, (∑ z, if z ∈ A then p else 0) = A.card * p := by
    intro A
    rw [← Finset.sum_filter, show (Finset.univ.filter fun z => z ∈ A) = A by ext; simp,
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib,hf,hf,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hp
  have hS : S.card ≤ _ := ball_loss ht r e x y (Or.inl hxy)
  have hT : T.card ≤ _ := ball_loss ht r e y x (Or.inr hxy)
  have hm : (ball X r e).card ≤ (ball X (r+1) e).card := by
    rw [card_ball,card_ball]
    exact ball_mono _ _ (by omega)
  rw [← Nat.cast_sub hm]
  exact_mod_cast (show S.card + T.card ≤
    2 * ((ball X (r+1) e).card - (ball X r e).card) by omega)

end LinearCycles
