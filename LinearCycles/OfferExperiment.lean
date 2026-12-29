module

public import LinearCycles.OfferReserve

/-! Count incidence with each allowed cell and apply the residual load estimate only on sites outside the original reservations. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Guards Tests Tour
variable {k d ρ δ L M : ℝ} {N : ℕ}
variable (out : Turn V → Option A) (allow : I → Finset (Turn V)) (marks : A → Finset V)
  (H : Finset V) (hb : 1 ≤ d/k) (F : A → V → ℝ)

theorem allow_total (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10)
    {f : Turn V → ℝ} (hn : ∀ q, 0 ≤ f q) :
    (∑ i, ∑ q ∈ allow i, f q) ≤ 10^10 * ∑ q, f q := by
  have he (i : I) : (∑ q ∈ allow i, f q) =
      ∑ q, if q ∈ allow i then f q else 0 := by
    rw [← Finset.sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro q _
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc q) (hn q)

omit [Fintype A] in
theorem offer_site (hn : ∀ z v, 0 ≤ F z v) (hf : ∀ z v, v ∈ marks z → 1 ≤ F z v)
    (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10)
    (ht : ∀ v ∉ H, (∑ q, Paths.extend (fun z => F z v) (out q)) / d ≤ M)
    (hd : 0 < d) (hk : 0 < k) (hm : 0 ≤ M) (v : V) :
    (∑ i, (bids I hb i).prob (fun b => v ∈ offerReserve out allow marks H i b)) ≤
      10^10*k*M := by
  by_cases hv : v ∈ H
  · simp [Law.prob,offer_mem,hv]
    positivity
  refine (sum_le_sum fun i _ => offer_charge out allow marks H hb F hn hf i v).trans ?_
  rw [← Finset.mul_sum]
  have hq (q : Turn V) : 0 ≤ Paths.extend (fun z => F z v) (out q) := by
    cases out q with
    | none => exact le_rfl
    | some z => exact hn z v
  have h := (allow_total allow hc hq).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp (ht v hv)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d/k)⁻¹)).trans_eq ?_
  field_simp

variable (hn : ∀ z v, 0 ≤ F z v) (hf : ∀ z v, v ∈ marks z → 1 ≤ F z v)
    (ha : ∀ i, (allow i).card ≤ 10^10) (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10)
    (hs : ∀ z, ((marks z).card:ℝ) ≤ L) (hL : 0 ≤ L) (hN : 10^10*L ≤ N)
    (ht : ∀ v ∉ H, (∑ q, Paths.extend (fun z => F z v) (out q)) / d ≤ M)
    (hd : 0 < d) (hk : 0 < k) (hm : 0 ≤ M) (hu : 10^10*k*M ≤ ρ)
    (hr : (d/k)⁻¹ ≤ δ) (hδ : δ ≤ 1/2)

def offerExperiment : Experiment (bids I hb) V ρ δ N where
  reserve := offerReserve out allow marks H
  size := offer_size out allow marks H ha hs hL hN
  site v := (offer_site out allow marks H hb F hn hf hc ht hd hk hm v).trans hu
  rare i := (offer_rare out allow marks H hb i).trans hr
  positive := le_trans (by positivity) hu
  small := hδ

end LinearCycles.Sampling
end
