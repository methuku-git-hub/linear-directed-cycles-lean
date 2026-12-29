module

public import LinearCycles.ReturnScale

/-! A marked adjacent pair can spoil either of its turns. Both sides of every remaining turn have small return cost. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}

def pairCost (i : p.slots) := s.returnCost (p.record i) (p.record (p.succSlot i))
def highPairs := univ.filter fun i => returnCut s.size D₂ ≤ p.pairCost i
def spoiled := p.highPairs ∪ p.highPairs.image p.succSlot
def safe := univ \ p.spoiled

theorem pairCost_nn (i : p.slots) : 0 ≤ p.pairCost i :=
  s.returnCost_nn _ _

theorem safe_out (hi : i ∈ p.safe) : p.pairCost i < returnCut s.size D₂ := by
  by_contra! hh
  exact (mem_sdiff.mp hi).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ i,hh⟩)))

theorem safe_in (hi : p.succSlot i ∈ p.safe) : p.pairCost i < returnCut s.size D₂ := by
  by_contra! hh
  exact (mem_sdiff.mp hi).2 (mem_union.mpr (.inr
    (mem_image_of_mem p.succSlot (mem_filter.mpr ⟨mem_univ i,hh⟩))))

theorem pair_charge :
    (p.highPairs.card:ℝ) * returnCut s.size D₂ ≤ p.nextCost s.returnCost := by
  calc
    _ = ∑ _ ∈ p.highPairs, returnCut s.size D₂ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ p.highPairs, p.pairCost i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, p.pairCost i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => p.pairCost_nn i)
    _ = _ := rfl

def FewReturns :=
  (p.spoiled.card:ℝ) ≤ 2 * (arcRate γ₀ s.size * Nat.card V / s.size)

theorem few_returns (hN : ReturnScale α C u D₂ s.size)
    (hc : p.nextCost s.returnCost ≤ 8192 * arcRate γ₀ s.size * (s.size:ℝ)^200 *
      comparisonCost (s := s) s.returnCost) : p.FewReturns := by
  have hp := G.scales.positive.le
  have hh := comparison_returns hs hN.spread hN.four
  rw [← Nat.card_eq_fintype_card] at hh
  have ht : (p.highPairs.card:ℝ) ≤ arcRate γ₀ s.size * Nat.card V / s.size := by
    apply le_of_mul_le_mul_right _ (returnCut_pos (lt_of_lt_of_le (by decide) hN.large) D₂)
    exact p.pair_charge.trans (hc.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (hN.bound hp (Nat.cast_nonneg _))))
  have hm : p.spoiled.card ≤ p.highPairs.card + p.highPairs.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  unfold FewReturns
  rw [two_mul]
  exact le_trans (by exact_mod_cast hm : (p.spoiled.card:ℝ) ≤ p.highPairs.card + (p.highPairs.card:ℝ))
    (add_le_add ht ht)

theorem many_safe (hN : 16 ≤ s.size) (hf : p.FewReturns) :
    arcRate γ₀ s.size * Nat.card V / 4 ≤ (p.safe.card:ℝ) := by
  have hn : (16:ℝ) ≤ s.size := by exact_mod_cast hN
  have hp : 0 ≤ arcRate γ₀ s.size * Nat.card V := mul_nonneg G.scales.positive.le (Nat.cast_nonneg _)
  have he : (p.safe.card:ℝ) + p.spoiled.card = p.size := by
    exact_mod_cast (show p.safe.card + p.spoiled.card = p.size by
      rw [safe,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin])
  have hm := div_le_div_of_nonneg_left hp (by norm_num : (0:ℝ) < 16) hn
  unfold FewReturns at hf
  linarith only [hf,he,hm,hp,p.bounds.1]

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
