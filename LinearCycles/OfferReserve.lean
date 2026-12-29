module

public import LinearCycles.OfferEvents
public import LinearCycles.GuardSet

/-! On a positive offer reserve every marked site of an allowed record except those already reserved in the first experiment. -/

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

def marked (q : Turn V) : Finset V := (out q).elim ∅ marks

def offerReserve (i : I) (b : Bool) : Finset V :=
  if b then ((allow i).biUnion (marked out marks)) \ H else ∅

omit [Fintype I] [Fintype V] [Fintype A] in
theorem offer_mem (i : I) (v : V) (b : Bool) :
    v ∈ offerReserve out allow marks H i b ↔
      b ∧ (∃ q ∈ allow i, v ∈ marked out marks q) ∧ v ∉ H := by
  cases b <;> simp [offerReserve]

omit [Fintype I] [Fintype V] [Fintype A] in
theorem offer_size (ha : ∀ i, (allow i).card ≤ 10^10)
    (hm : ∀ z, ((marks z).card:ℝ) ≤ L) (hL : 0 ≤ L) (hn : 10^10*L ≤ N)
    (i : I) (b : Bool) : (offerReserve out allow marks H i b).card ≤ N := by
  have ht (q : Turn V) : ((marked out marks q).card:ℝ) ≤ L := by
    unfold marked
    cases out q with
    | none => simpa using hL
    | some z => exact hm z
  cases b
  · simp [offerReserve]
  simp only [offerReserve,ite_true]
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun q _ => ht q).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ha i) hL).trans hn

omit [Fintype I] [Fintype V] [Fintype A] in
theorem offer_rare (i : I) :
    (bids I hb i).prob (fun b => (offerReserve out allow marks H i b).Nonempty) ≤ (d/k)⁻¹ := by
  have hp : 0 < d/k := lt_of_lt_of_le zero_lt_one hb
  simp [prob_sum,bids,coin,offerReserve, -inv_div]
  split <;> first | exact le_refl _ | exact inv_nonneg.mpr hp.le

omit [Fintype I] [Fintype V] [Fintype A] in
theorem offer_charge (hn : ∀ z v, 0 ≤ F z v) (hf : ∀ z v, v ∈ marks z → 1 ≤ F z v)
    (i : I) (v : V) :
    (bids I hb i).prob (fun b => v ∈ offerReserve out allow marks H i b) ≤
      (d/k)⁻¹ * ∑ q ∈ allow i, Paths.extend (fun z => F z v) (out q) := by
  have hp : 0 < d/k := lt_of_lt_of_le zero_lt_one hb
  have ht (q : Turn V) (_ : q ∈ allow i) : 0 ≤ Paths.extend (fun z => F z v) (out q) := by
    cases out q with
    | none => exact le_rfl
    | some z => exact hn z v
  simp only [prob_sum,Fintype.sum_bool,offer_mem,Bool.false_eq_true,false_and,ite_false,
    add_zero,true_and,bids,coin,ite_true]
  split
  next h =>
    obtain ⟨⟨q,hq,hv⟩,_⟩ := h
    refine le_mul_of_one_le_right (inv_nonneg.mpr hp.le) (le_trans ?_ (single_le_sum ht hq))
    unfold marked at hv
    cases he : out q with
    | none => simp [he] at hv
    | some z => exact hf z v (by simpa [he] using hv)
  exact mul_nonneg (inv_nonneg.mpr hp.le) (sum_nonneg ht)

end LinearCycles.Sampling
end
