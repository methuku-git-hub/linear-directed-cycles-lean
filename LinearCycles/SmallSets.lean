module

public import LinearCycles.MarkProduct

/-! Arbitrary small sets, with the same proof for a single family and for all the terms at a fixed strong root. The omitted slots may include a root window as well as both end strips. -/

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

theorem sum_scaled (C : Finset I) (hm : 0 < M) (hs : 8*(C.card:ℝ) ≤ M)
    (ht : 0 ≤ t) (W : Finset I → ℝ) (h : ∀ A, M^A.card * W A ≤ t) :
    ∑ A ∈ C.powerset, 4^A.card * W A ≤ 2*t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (marking_sum C hm hs) ht)
  rw [Finset.sum_mul]
  refine sum_le_sum fun A _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h A)
    (by positivity : 0 ≤ (4/M)^A.card))
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hm.ne']

theorem small_sets (L : Finset ν) (Q : ν → Slots I V) (T : ν → Finset I)
    (W : ∀ z, Prices (Q z) (spacing N) c₀) (hc : c₀ ≤ 2) (h : LastScale r N)
    (hu : ∀ z ∈ L, (Q z).active ⊆ U₀)
    (hk : ∀ z ∈ L, (Q z).bounded (spacing N) (windowSize r N))
    (ht : ∀ z ∈ L, (T z \ (Q z).active).card ≤ 2*windowSize r N)
    (hf : 1 ≤ F₀) (hd : U₀.card ≤ N^2) (hs : S.card ≤ N^F₀)
    (ha : ∀ A : Finset (I × V),
      markFactor N F₀^A.card * ∑ z ∈ L, (W z).value A ≤ (N:ℝ)^110) :
    ∑ z ∈ L, (W z).value ∅ * exp (bonus N * ((visitsIn (T z) (Q z).label S).card:ℝ)) ≤
      4*(N:ℝ)^110 := by
  refine (sum_le_sum fun z hz =>
    (W z).small_set hc h (hu z hz) (hk z hz) (ht z hz) S).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  simp_rw [← Finset.mul_sum]
  have hp := h.pos
  have he := sum_scaled _ (by unfold markFactor; positivity : 0 < markFactor N F₀)
    (small_domain h.large hf hd hs) (by positivity : 0 ≤ (N:ℝ)^110)
    (fun A => ∑ z ∈ L, (W z).value A) ha
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end LinearCycles.Guards
end
