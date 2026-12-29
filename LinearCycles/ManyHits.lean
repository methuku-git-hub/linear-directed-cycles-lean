module

public import LinearCycles.PermutationDraw

/-! A union bound over prescribed image sets of the threshold size. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour.Mix
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}
open Law Tests

theorem union_cost {I : Type} (p : Law E) (M : Finset I) (B : E → Prop)
    (A : I → E → Prop) (f : I → ℝ) (hc : ∀ x, B x → ∃ i ∈ M, A i x)
    (hp : ∀ i ∈ M, p.prob (A i) ≤ f i) : p.prob B ≤ ∑ i ∈ M, f i := by
  refine le_trans ?_ (sum_le_sum hp)
  unfold prob
  rw [← Law.sum]
  apply Law.mono
  intro x
  have hn (i : I) (_ : i ∈ M) : (0:ℝ) ≤ if A i x then 1 else 0 := by split <;> norm_num
  split
  next h =>
    obtain ⟨i,hi,he⟩ := hc x h
    exact (ite_eq_left he).symm.trans_le (single_le_sum hn hi)
  exact sum_nonneg hn

abbrev Label := Fin 1000
abbrev Maps (E : Type) := Label → Perm E

variable {I : Type} [Fintype I]

def internal (S : Finset E) (π : I → Perm E) :=
  (univ ×ˢ S).filter (fun z => π z.1 z.2 ∈ S)

theorem many_hits (I : Type) [Fintype I] [DecidableEq I] [Nonempty E] (S : Finset E) (k : ℕ) :
    (draw I E).prob (fun π => k < (internal S π).card) ≤
    ↑((Fintype.card I*S.card).choose k) * (S.card / (Fintype.card E:ℝ))^k := by
  let M := powersetCard k ((univ : Finset I) ×ˢ S)
  refine (union_cost (draw I E) M _ (hits S)
    (fun _ => (S.card / (Fintype.card E:ℝ))^k) ?_ ?_).trans ?_
  · intro π hπ
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hπ.le
    exact ⟨T,mem_powersetCard.mpr ⟨hT.trans (filter_subset _ _),ht⟩,
      fun z hz => (mem_filter.mp (hT hz)).2⟩
  · intro T hT
    simpa only [(mem_powersetCard.mp hT).2] using hits_bound S T
  simp only [M,sum_const,nsmul_eq_mul,card_powersetCard,card_product,card_univ]
  exact le_rfl

end LinearCycles.Tour.Mix
end
