module

public import LinearCycles.SmallSets

/-! An additional coefficient may encode both the final event and the cost of restoring a witness window. Keep the same polynomial bound by reserving a factor of two in the marked estimates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {A B : Finset (I × V)} {a : I} {m : I × V} {v : V}
variable {Q : Slots I V} {U₀ T : Finset I} {S : Finset V}

def Prices.times (W : Prices Q D c₀) (b : ℝ) (hb : 0 ≤ b) : Prices Q D c₀ where
  value A := W.value A * b
  nonneg A := mul_nonneg (W.nonneg _) hb
  factor := W.factor
  support A h := W.support A (pos_of_mul_pos_left h hb)
  compare := by
    intro A a ha
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (W.compare _ _ ha) hb

theorem weighted_sets (L : Finset ν) (Q : ν → Slots I V) (T : ν → Finset I)
    (W : ∀ z, Prices (Q z) (spacing N) c₀) (hc : c₀ ≤ 2) (h : LastScale r N)
    (hu : ∀ z ∈ L, (Q z).active ⊆ U₀)
    (hk : ∀ z ∈ L, (Q z).bounded (spacing N) (windowSize r N))
    (ht : ∀ z ∈ L, (T z \ (Q z).active).card ≤ 2*windowSize r N)
    (hf : 1 ≤ F₀) (hd : U₀.card ≤ N^2) (hs : S.card ≤ N^F₀)
    (c f : ν → ℝ) (hn : ∀ z, 0 ≤ c z)
    (hh : ∀ z ∈ L, f z ≤ 2*((W z).value ∅ * c z))
    (ha : ∀ A : Finset (I × V),
      markFactor N F₀^A.card * ∑ z ∈ L, (W z).value A * c z ≤ (N:ℝ)^110/2) :
    ∑ z ∈ L, f z * exp (bonus N * ((visitsIn (T z) (Q z).label S).card:ℝ)) ≤
      4*(N:ℝ)^110 := by
  let W' := fun z => (W z).times (c z*2) (mul_nonneg (hn z) (by norm_num))
  refine le_trans (sum_le_sum fun z hz => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    (small_sets L Q T W' hc h hu hk ht hf hd hs ?_)
  · exact (hh z hz).trans_eq (by simp only [W',Prices.times]; ring)
  intro A
  simp only [W',Prices.times,← mul_assoc,← Finset.sum_mul]
  linarith only [ha A]

end LinearCycles.Guards
end
