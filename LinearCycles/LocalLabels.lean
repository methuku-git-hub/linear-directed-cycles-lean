module

public import LinearCycles.WitnessVolume
public import LinearCycles.FirstCounts

/-! Through any fixed sampled arc, the number of lists that can have a witness of size n is at most exp(7n). -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade Region Real
variable [Fintype V] {F r : ℕ} {X : Digraph V} {L τ : ℝ} {D : Record.Decoder V}
  (net : Network X r τ B Z W) (hτ : τ ≤ 1/10^6)
  (hB : 0 < B) (hL : 10^18 ≤ L) (hp : 0 < p)
variable (hc : Counted X r B L Z W F D) (hv : ∀ v, ((around X (100*r) v).card:ℝ) ≤ exp L)

include net hτ hB hL hp in
theorem limit_height (hd : 10^24*L*L ≤ p*B) (l : Test Z (admissible X r D L B Z W F)) :
    L*(places l).card ≤ limits X r F D L B p Z W l := by
  have hl : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 10^24*L by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans
    (limits_lower net hτ hB hL hp l)

include net hτ hB hL hp hc hv in
theorem label_count (hd : 10^24*L*L ≤ p*B) (x : Active R) (n : ℕ) :
    ((univ.filter fun l => x ∈ testsOn R X r F D L B Z W l ∧
      limits X r F D L B p Z W l ≤ n).card:ℝ) ≤ exp (7*n) := by
  let A := admissible X r D L B Z W F
  let S := univ.filter fun l => x ∈ testsOn R X r F D L B Z W l ∧ limits X r F D L B p Z W l ≤ n
  have hl (i : Test Z A) (hi : i ∈ S) : L*(places i).card ≤ n :=
    (limit_height net hτ hB hL hp hd i).trans (mem_filter.mp hi).2.2
  have hn : ((Icc 1 n).card:ℝ) ≤ exp n := by
    rw [Nat.card_Icc,show n+1-1 = n by omega]
    linarith [add_one_le_exp n]
  rw [show (7:ℝ)*n = n+6*n by ring]
  refine exp_price (A := S) (fun l m => (places l).card = m) ?_ hn ?_
  · intro i hi
    refine ⟨_,mem_Icc.mpr ⟨places_pos i,Nat.cast_le (α := ℝ) |>.mp ?_⟩,rfl⟩
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ L)).trans (hl i hi)
  intro m _
  rw [filter_congr_decidable S (fun i => (places i).card = m)]
  let Y := S.filter fun i => (places i).card = m
  by_cases he : Y.Nonempty
  case neg =>
    change (Y.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  have hs : Y ⊆ (nearTests X r Z A (start x)).filter fun i => (places i).card = m := by
    intro i hi
    simp only [Y,S,mem_filter] at hi
    have hu := (mem_filter.mp hi.1.2.1).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (tail_near net.localArc i x.val hu).mono (by omega)⟩,hi.2⟩
  obtain ⟨i,hi⟩ := he
  have hy := hl i (mem_filter.mp hi).1
  rw [(mem_filter.mp hi).2] at hy
  have hloc (l) (hl : l ∈ A) := (mem_filter.mp hl).2.1
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((index_count (by linarith : 36 ≤ L) hv
    hloc hc.number _ _).trans (exp_le_exp.mpr (by linarith only [hy])))

end LinearCycles.Tests
end
