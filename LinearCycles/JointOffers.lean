module

public import LinearCycles.OfferConflict
public import LinearCycles.RuleDeletion
public import LinearCycles.PairMean

/-! Ordered pair constraints exclude every incompatible pair of unsaturated offers. Their expectations use the two independent coins. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

namespace Ledger
variable (L : Ledger I T V N D₂) {i j : I} {q t : T} {k : T ⊕ V}
variable {r : ℝ} (hr : 1 ≤ r) {y : I → Bool} {S : Finset I}

def joint (u : I × I) : Finset I := {u.1,u.2}

def charge (u : I × I) := 2*L.conflict u.1 u.2/contactCut N

def pairs : Rules I (fun _ : I => Bool) where
  Id := I × I
  uses := joint
  fee u y := if y u.1 ∧ y u.2 then L.charge u else 0
  nn u y := by
    split
    · exact div_nonneg (mul_nonneg (by norm_num) (L.conflict_nn _ _)) (by unfold contactCut; positivity)
    exact le_rfl

theorem pair_rank : L.pairs.rank 2 := fun u =>
  (card_insert_le u.1 {u.2}).trans (by simp)

theorem pair_reads : L.pairs.reads id := by
  intro u x y h
  change Agree (joint u) x y at h
  change (if x u.1 ∧ x u.2 then L.charge u else 0) = if y u.1 ∧ y u.2 then L.charge u else 0
  rw [h u.1 (by simp [joint]),h u.2 (by simp [joint])]

theorem no_conflict (hc : 0 < contactCut N) (h : L.pairs.obeys y S) (hi : i ∈ S)
    (hj : j ∈ S) (hi' : y i) (hj' : y j) : L.conflict i j < contactCut N := by
  have ht : (i,j) ∈ univ.filter (fun u => i ∈ joint u ∧ joint u ⊆ S) := by
    exact mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _,
      insert_subset hi (singleton_subset_iff.mpr hj)⟩
  have hu := (single_le_sum (fun u _ => L.pairs.nn u y) ht).trans (h i hi)
  change (if y i ∧ y j then 2*L.conflict i j / contactCut N else 0) ≤ 1 at hu
  rw [ite_eq_left ⟨hi',hj'⟩,div_le_one hc] at hu
  linarith

variable [DecidableEq I]

def coins (I : Type) (hr : 1 ≤ r) := fun _ : I => coin r hr

theorem pair_expectation (i j : I) :
    (independent (coins I hr)).mean (L.pairs.fee (i,j)) = r⁻¹*(r⁻¹*L.charge (i,j)) := by
  by_cases h : i = j
  · subst j
    simp [pairs,charge,L.conflict_self]
  change (independent (coins I hr)).mean (fun y => if y i ∧ y j then L.charge (i,j) else 0) = _
  rw [Tests.pair_mean (coins I hr) i j h (fun a b => if a ∧ b then L.charge (i,j) else 0)]
  simp [coins,coin,Law.mean]

end Ledger

end LinearCycles.Sampling
end
