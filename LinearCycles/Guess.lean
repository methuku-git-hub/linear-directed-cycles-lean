module

public import LinearCycles.OrbitLaw

/-! Small lists for the junction of a product of kernels. Additional
transitions on either end do not increase the worst success probability. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {A B E : Kernel V} {D ξ : ℝ}

def Guess (A B : Kernel V) (D ξ : ℝ) :=
  ∀ a : V, ∀ S : V → Finset V, (∀ b, ((S b).card : ℝ) ≤ D) →
    (∑ b, ∑ v ∈ S b, A a v * B v b) ≤ ξ

theorem Guess.prepend (h : Guess A B D ξ) (he : Stochastic X E) :
    Guess (conv E A) B D ξ := by
  intro a S hs
  simp only [conv,Finset.sum_mul,mul_assoc]
  conv_lhs =>
    arg 2; ext b; rw [sum_comm]
  rw [sum_comm]
  have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i S hs)
    (he.nonneg a i)
  rw [← Finset.sum_mul,he.row,one_mul] at hh
  simp only [← Finset.mul_sum]
  exact hh

theorem Guess.append (h : Guess A B D ξ) (he : Stochastic X E) :
    Guess A (conv B E) D ξ := by
  intro a S hs
  let f (i b : V) := ∑ v ∈ S b, A a v * B v i
  have hm (i) : ∃ z, ∀ b, f i b ≤ f i z := by
    obtain ⟨z,_,hz⟩ := exists_max_image univ (f i) ⟨a,mem_univ _⟩
    exact ⟨z,fun b => hz b (mem_univ _)⟩
  choose z hz using hm
  calc
    _ = ∑ i, ∑ b, f i b * E i b := by
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      unfold f conv
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ i, ∑ b, f i (z i) * E i b :=
      sum_le_sum fun i _ => sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hz i b) (he.nonneg _ _)
    _ ≤ ξ := by
      simp_rw [← Finset.mul_sum,he.row,mul_one]
      exact h a (fun i => S (z i)) (fun i => hs _)

theorem violations (hK : Stochastic X K) (hD : 0 < D) (a b : V) :
    ((univ.filter fun v => K a v * K v b > D⁻¹ * two K a b).card : ℝ) ≤ D := by
  let S := univ.filter fun v => K a v * K v b > D⁻¹ * two K a b
  by_cases hs : S.Nonempty
  · have hn : 0 ≤ two K a b := (conv_stochastic hK hK).nonneg _ _
    have hf : (∑ _ ∈ S, D⁻¹ * two K a b) < ∑ v ∈ S, K a v * K v b :=
      sum_lt_sum_of_nonempty hs (fun _ hv => (mem_filter.mp hv).2)
    have hm : (∑ v ∈ S, K a v * K v b) ≤ two K a b := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => mul_nonneg (hK.nonneg _ _) (hK.nonneg _ _))
    have hx := hf.trans_le hm
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← div_eq_mul_inv] at hx
    by_contra! hh
    have hu : 1 < (S.card : ℝ) / D := (one_lt_div hD).mpr hh
    exact (not_le.mpr hx) (le_mul_of_one_le_left hn hu.le)
  change (S.card:ℝ) ≤ D
  simp [not_nonempty_iff_eq_empty.mp hs,hD.le]

theorem Guess.bad_middle (h : Guess K K D ξ) (hk : Stochastic X K) (hd : 0 < D) (a : V) :
    badMiddle K D a ≤ ξ := by
  simpa only [badMiddle,sum_filter] using h a _ (violations hk hd a)

end LinearCycles.Kernel
end
