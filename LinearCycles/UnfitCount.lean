module

public import LinearCycles.PartnerScale

/-! An arc has few partners lost to equal endpoints, failures or excessive contact. Both roles are counted together. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Allocation Tests Tour Real
variable {N : ℕ} {A₀ : Finset (Arc V)} {j : Arc V}
  {q t : Turn V} {Y : Turn V → V → ℝ} {D : ℝ}
variable {f : Turn V → ℝ}

def unfit (N : ℕ) (A₀ : Finset (Arc V)) (Y : Turn V → V → ℝ) (f : Turn V → ℝ)
    (q : Turn V) := q.1 = q.2 ∨ 1 ≤ f q ∨ partnerCap N < burden N A₀ Y q

theorem count_unfit (a : PartnerScale N) (hn : ∀ q v, 0 ≤ Y q v)
    (hf : ∀ q, 0 ≤ f q)
    (hp : ∑ q ∈ touching A₀ j, f q ≤ degreeScale N/10^28)
    (hu : ∑ q ∈ touching A₀ j, burden N A₀ Y q ≤ pairCap N * degreeScale N^2) :
    (((touching A₀ j).filter (unfit N A₀ Y f)).card : ℝ) ≤ degreeScale N/10^14 := by
  let H := touching A₀ j
  have he : (∑ q ∈ H, if q = (j,j) then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> norm_num
  refine le_trans ?_ ((add_le_add (add_le_add he hp)
    (div_le_div_of_nonneg_right hu a.positive.le)).trans a.total)
  unfold H at *
  rw [Finset.sum_div,← sum_add_distrib,← sum_add_distrib,natCast_card_filter]
  refine sum_le_sum fun q hq => ?_
  have h₀ : (0:ℝ) ≤ if q = (j,j) then 1 else 0 := by split <;> norm_num
  have h₁ := hf q
  have h₂ : 0 ≤ burden N A₀ Y q / partnerCap N := div_nonneg (burden_nn hn _) a.positive.le
  by_cases h : unfit N A₀ Y f q
  · rw [ite_eq_left h]
    rcases h with hh|hh|hh
    · have hj := (ends_pair q j).mp (mem_filter.mp hq).2.1
      have h' : q = (j,j) := by rcases hj with h'|h' <;> exact Prod.ext (by grind) (by grind)
      rw [ite_eq_left h']
      linarith
    · linarith
    have hi := (one_lt_div a.positive).mpr hh
    linarith
  rw [ite_eq_right h]
  exact add_nonneg (add_nonneg h₀ h₁) h₂

end LinearCycles.Sampling
end
