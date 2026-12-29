module

public import LinearCycles.ExitPrice
public import LinearCycles.ManyHits

/-! Sum over all subsets of the mandatory exits at one cardinality. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour.Mix
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}
open Law Tests

variable {I : Type} [Fintype I] [DecidableEq I]

def failure (S : Finset E) (π : I → Perm E) :=
  800*S.card < (internal S π).card ∨
  (10^9*S.card ≤ Fintype.card E ∧ 10*S.card < (internal S π).card)

variable [Nonempty E]

theorem fail_bound (hi : Fintype.card I = 1000) {S : Finset E}
    (hs : 2*S.card ≤ Fintype.card E) :
    (draw I E).prob (failure S) ≤ 2*(S.card / (Fintype.card E:ℝ))^(6*S.card) := by
  let b : ℝ := Fintype.card E
  have hb : 0 < b := by unfold b; positivity
  have hh : 2*S.card ≤ b := by unfold b; exact_mod_cast hs
  have ht (k : ℕ) := many_hits I S k
  simp_rw [hi] at ht
  unfold failure
  rw [two_mul]
  refine (prob_union _ _ _).trans (add_le_add ((ht _).trans
    (eight_price _ (by positivity) ?_)) ?_)
  · rw [div_le_div_iff₀ hb (by norm_num)]; linarith
  by_cases hg : 10^9*S.card ≤ Fintype.card E
  · simp only [hg,true_and]
    have hh' : 10^9*(S.card:ℝ) ≤ b := by unfold b; exact_mod_cast hg
    refine (ht _).trans (tiny_price _ (by positivity) ?_)
    rw [div_le_div_iff₀ hb (by norm_num)]
    linarith
  simp only [hg,false_and,prob_sum,ite_false,sum_const_zero]
  positivity

def atSize (a : ℕ) (π : I → Perm E) :=
  ∃ S : Finset E, S.card = a ∧ failure S π

theorem size_bound (hi : Fintype.card I = 1000) {a : ℕ}
    (ha : a ∈ Icc 1 (Fintype.card E/2)) :
    (draw I E).prob (atSize a) ≤ 2*(1/10:ℝ)^a := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  have hs : 2*a ≤ Fintype.card E := by omega
  refine (union_cost _ (powersetCard a (univ : Finset E)) _ failure
    (fun _ => 2*((a:ℝ) / Fintype.card E)^(6*a)) ?_ ?_).trans ?_
  · rintro π ⟨S,he,hf⟩
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ S,he⟩,hf⟩
  · intro S hS
    have he := (mem_powersetCard.mp hS).2
    rw [← he]
    exact fail_bound hi (he ▸ hs)
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (all_price h₁ hs) (by norm_num)

end LinearCycles.Tour.Mix
end
