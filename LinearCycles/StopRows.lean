module

public import LinearCycles.CommonLength
public import LinearCycles.StopContinuous
public import LinearCycles.LossBounds

/-! Applying the common-choice theorem to stopping lengths. Conditional
endpoints and hazards need regularity only when they can be used. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Restriction
open DirectedCycles Finset Real
open scoped Classical

variable {a b p : ℝ}

open Kernel Subdivision
variable {V : Type} [Fintype V] {X : Digraph V} {N : ℕ}

theorem stop_rows [Nonempty (Edge X)] (ℓ : ℕ) (hl : 10^5 < ℓ)
    (h : (Edge X → ℝ) → ℕ → ℝ) (A : (Edge X → ℝ) → ℕ → Kernel V)
    (hh : ∀ w ∈ domain (Edge X), ∀ i, 0 ≤ h w i ∧ h w i ≤ 1)
    (hc : ∀ w ∈ domain (Edge X), ∀ i, survival (h w) i ≠ 0 →
      ContinuousWithinAt (fun q => h q i) (domain (Edge X)) w)
    (he : ∀ w ∈ domain (Edge X), ∃ i < N, h w i = 1)
    (hs : ∀ w ∈ domain (Edge X), ∀ i < N, Stochastic X (A w i))
    (ha : ∀ w ∈ domain (Edge X), ∀ i < N, stop (h w) i ≠ 0 →
      ∀ a b, ContinuousWithinAt (fun q => A q i a b) (domain (Edge X)) w)
    (hf : ∀ w ∈ domain (Edge X), ∀ i < N, stop (h w) i ≠ 0 →
      average X w (A w i) ≤ 1/10^6) :
    ∃ w ∈ domain (Edge X), ∃ j, Chosen X (fun i : Fin N => ℓ+i.val)
      (fun i => stop (h w) i.val) (fun i => A w i.val) j := by
  refine common_length (fun i j he => Fin.ext (Nat.add_left_cancel he))
    (fun i => by omega) (fun w i => stop (h w) i.val) (fun w i => A w i.val)
    (fun w hw i => mul_nonneg (survive_mem (hh w hw) _).1 (hh w hw _).1)
    ?_ (fun w hw i => hs w hw _ i.isLt) ?_ (fun w hw i => hf w hw _ i.isLt)
  · intro w hw
    obtain ⟨i,hi,h'⟩ := he w hw
    exact terminal_norm _ hi h'
  intro i a b
  apply terminal_cont (A := fun w k => A w k a b) hh hc
  · intro w hw
    have ht := hs w hw i.val i.isLt
    exact ⟨ht.nonneg _ _,(single_le_sum (fun v _ => ht.nonneg a v)
      (mem_univ b)).trans_eq (ht.row a)⟩
  exact fun w hw e => ha w hw _ i.isLt e a b

theorem stop_exists {h : ℕ → ℝ} (hn : 0 < N) (hf : survival h (N-1) ≠ 0 → h (N-1) = 1) :
    ∃ i < N, h i = 1 := by
  by_cases he : survival h (N-1) = 0
  · obtain ⟨i,hi,hh⟩ := prod_eq_zero_iff.mp he
    exact ⟨i,lt_trans (mem_range.mp hi) (by omega), (sub_eq_zero.mp hh).symm⟩
  exact ⟨N-1,by omega,hf he⟩

end LinearCycles.Restriction
end
