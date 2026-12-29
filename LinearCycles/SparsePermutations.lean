module

public import LinearCycles.ExitFailure

/-! One family of a thousand permutations satisfying both bounds for all sets at once. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour.Mix
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}
open Law Tests

def Sparse {I : Type} [Fintype I] (π : I → Perm E) : Prop :=
  (∀ S : Finset E, 2*S.card ≤ Fintype.card E → (internal S π).card ≤ 800*S.card) ∧
  (∀ S : Finset E, 10^9*S.card ≤ Fintype.card E → (internal S π).card ≤ 10*S.card)

theorem series (n : ℕ) :
    ∑ a ∈ Icc 1 n, 2*(1/10:ℝ)^a ≤ (1 - (1/10:ℝ)^n)/4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),pow_succ]
    linarith [show (0:ℝ) ≤ (1/10:ℝ)^n by positivity]

theorem sparse_draw (I E : Type) [Fintype I] [DecidableEq I] [Fintype E]
    (hi : Fintype.card I = 1000) : ∃ π : I → Perm E, Sparse π := by
  cases isEmpty_or_nonempty E with
  | inl h =>
    refine ⟨fun _ => 1,?_⟩
    constructor <;> intro S _ <;> rw [Subsingleton.elim S ∅] <;> simp [internal]
  | inr h =>
    let M := Icc 1 (Fintype.card E/2)
    have hu : (draw I E).prob (fun π => ¬ Sparse π) ≤ (1 - (1/10:ℝ)^(Fintype.card E/2))/4 := by
      refine (union_cost _ M _ atSize _ ?_ (fun _ ha => size_bound hi ha)).trans (series _)
      intro π hπ
      have he : ∃ S : Finset E, 2*S.card ≤ Fintype.card E ∧ failure S π := by
        rw [Sparse,not_and_or] at hπ
        push Not at hπ
        rcases hπ with ⟨S,hs,hh⟩|⟨S,hs,hh⟩
        · exact ⟨S,hs,.inl hh⟩
        exact ⟨S,by omega,.inr ⟨hs,hh⟩⟩
      obtain ⟨S,hs,hh⟩ := he
      have hp : 0 < S.card := by
        by_contra! h₀
        rw [card_eq_zero.mp (by omega : S.card = 0)] at hh
        simp [failure,internal] at hh
      exact ⟨S.card,mem_Icc.mpr ⟨hp,by omega⟩,S,rfl,hh⟩
    by_contra! hn
    have hh : (draw I E).prob (fun π => ¬ Sparse π) = 1 := by
      simp [prob,hn]
    rw [hh] at hu
    linarith [show (0:ℝ) ≤ (1/10:ℝ)^(Fintype.card E/2) by positivity]

theorem exists_sparse (E : Type) [Fintype E] : ∃ π : Maps E, Sparse π :=
  sparse_draw Label E (Fintype.card_fin _)

end LinearCycles.Tour.Mix
end
