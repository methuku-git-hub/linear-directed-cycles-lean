module

public import LinearCycles.JointOffers
public import LinearCycles.ColorTest
public import LinearCycles.CleanExists

/-! Count activated cells on any fixed set by exposing its independent offer variables. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}

def offers (L : Finset (Cell E)) (y : ↥L → Bool) :=
  (univ.filter fun i => y i = true).image Subtype.val

theorem offer_mem : q ∈ offers L z ↔ ∃ h : q ∈ L, z ⟨q,h⟩ = true := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨i.property,(mem_filter.mp hi).2⟩
  rintro ⟨h,hz⟩
  exact mem_image.mpr ⟨⟨q,h⟩,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩

theorem offers_sub : offers L z ⊆ L :=
  fun _ h => (offer_mem.mp h).choose

def indices (L M : Finset (Cell E)) := univ.filter fun i : ↥L => i.val ∈ M

theorem indices_size (hm : M ⊆ L) : (indices L M).card = M.card := by
  refine card_bij (fun i _ => i.val) (fun i h => (mem_filter.mp h).2)
    (fun _ _ _ _ e => Subtype.ext e) ?_
  exact fun i hi => ⟨⟨i,hm hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem offer_count (M : Finset (Cell E)) (z : ↥L → Bool) :
    (observed (fun _ y => y = true) (indices L M) z).card = (M ∩ offers L z).card := by
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro i hi
    simp only [observed,mem_filter] at hi
    obtain ⟨hi,hy⟩ := hi
    exact mem_inter.mpr ⟨(mem_filter.mp hi).2,offer_mem.mpr ⟨i.property,hy⟩⟩
  intro q hq
  obtain ⟨hq,hz⟩ := mem_inter.mp hq
  obtain ⟨h,he⟩ := offer_mem.mp hz
  refine ⟨⟨q,h⟩,?_,rfl⟩
  simp only [observed,indices,mem_filter,mem_univ,true_and]
  exact ⟨hq,he⟩

abbrev bids (L : Finset (Cell E)) (hr : 1 ≤ r) := Ledger.coins ↥L hr

theorem expected_bids (hm : M ⊆ L) :
    expected (bids L hr) (fun _ y => y = true) (indices L M) = r⁻¹ * M.card := by
  simp [expected,bids,Ledger.coins,coin,Law.prob,Law.mean,indices_size hm,mul_comm]

theorem bid_deviation (hm : M ⊆ L) (ht : 0 < Q) (he : r⁻¹ * M.card ≤ Q) :
    (independent (bids L hr)).prob (fun z => Q/25 <
      |((M ∩ offers L z).card:ℝ) - r⁻¹*M.card|) ≤ 2 * exp (-(Q/10000)) := by
  rw [← expected_bids hr hm] at he
  have hh := concentration _ _ _ ht he
  simp_rw [offer_count,expected_bids hr hm] at hh
  exact hh

end LinearCycles.Cascade
end
