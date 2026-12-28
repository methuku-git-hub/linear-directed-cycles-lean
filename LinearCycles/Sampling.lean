module

public import LinearCycles.Simultaneous

/-! One sparse sample preserving many nonnegative local sums. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open Finset Real
open scoped Classical

def coin (B : ℝ) (hB : 1 ≤ B) : Law Bool where
  mass y := if y then B⁻¹ else 1 - B⁻¹
  nonneg y := by
    have h : 0 < B := by linarith
    split
    · positivity
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hB)
  norm := by simp

def payout (B w : ℝ) (a : Bool) := if a then B*w else 0

theorem coin_mean {B : ℝ} (hB : 1 ≤ B) (w : ℝ) : (coin B hB).mean (payout B w) = w := by
  have h : 0 < B := by linarith
  simp [mean,coin,payout,← mul_assoc,h.ne']

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def sampleTail (B ρ t : ℝ) := 2 * exp (-(t^2 / (4*(4*(B*ρ)+B*ρ*t))))

/-- For weights of total at most two and atom bound ρ, the sampled sum
is rescaled by B. The dependency degree comes only from intersecting supports. -/
theorem sample (S : κ → Finset ι) (N : κ → Finset κ)
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (S i) (S j)) (w : κ → ι → ℝ)
    (hd : ∀ k i, i ∉ S k → w k i = 0) (h₀ : ∀ k i, 0 ≤ w k i)
    (hs : ∀ k, ∑ i, w k i ≤ 2)
    {B ρ t : ℝ} (hb : 1 ≤ B) (hr : 0 < ρ) (hm : ∀ k i, w k i ≤ ρ)
    (ht : 0 < t) (h₁ : sampleTail B ρ t ≤ 1/48)
    (h₂ : ∀ k, (N k).card * sampleTail B ρ t ≤ 1/4) :
    ∃ Z : Finset ι, ∀ k, |B * (∑ i ∈ Z, w k i) - ∑ i, w k i| ≤ t := by
  have hB : 0 < B := by linarith
  let P : ∀ _i : ι, Law Bool := fun _ => coin B hb
  let c := fun k i => payout B (w k i)
  let F := fun k (x : ι → Bool) => ∑ i, c k i (x i)
  have hd' (k : κ) : Depends (S k) (F k) := by
    intro x y e
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ S k
    · rw [e i h]
    simp [c,payout,hd k i h]
  have ho (k : κ) : Oscillates (F k) (c k) := by
    apply sum_osc
    intro i a
    cases a <;> simp [c,payout,mul_nonneg hB.le (h₀ k i)]
  have ha (k : κ) (i : ι) (a : Bool) : c k i a ≤ B*ρ := by
    cases a
    · exact show (0:ℝ) ≤ B*ρ by positivity
    exact mul_le_mul_of_nonneg_left (hm k i) hB.le
  have he (k : κ) : ∑ i, (P i).mean (c k i) = ∑ i, w k i :=
    sum_congr rfl fun _ _ => coin_mean hb _
  have hv (k : κ) : 2*(B*ρ)*∑ i, (P i).mean (c k i) ≤ 4*(B*ρ) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hs k) (by positivity : 0 ≤ 2*(B*ρ))).trans_eq (by ring)
  obtain ⟨x,hx⟩ := simultaneous (Ω := fun _ => Bool) P S N hn F c hd' ho ha
    (by positivity) hv (by positivity) ht h₁ h₂
  refine ⟨univ.filter fun i => x i,fun k => ?_⟩
  have hmean : (independent P).mean (F k) = ∑ i, w k i := (sum_mean P (c k)).trans (he k)
  have h := hx k
  rw [hmean] at h
  simpa [F,c,payout,sum_filter,Finset.mul_sum,mul_ite] using h

end LinearCycles.Law
end
