module

public import LinearCycles.ReverseTest
public import LinearCycles.AdaptiveCount

/-! Sum the reverse conditional comparisons by residue class. A density bound D on the entire law costs T log D, regardless of the number of possible cut positions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Intervals
variable {A : Type} [Fintype A] {P Q : Law A} {G H : ℕ → A → ℝ}
    {T : ℕ} {S : Finset ℕ} {D : ℝ}

variable (h : ReverseComparison Q G H S T)
include h

theorem ReverseComparison.moment {s : Finset ℕ} (hs : s ⊆ S) (ht : Spaced s T) :
    Q.mean (fun x => exp (∑ i ∈ s, (G i x/4-H i x))) ≤ 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨i,hi,hm⟩ := exists_min_image s id hne
    change ∀ j ∈ s, i ≤ j at hm
    have hh := ih (s.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hs)
      (fun j hj k hk => ht j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    let F := fun x => exp (∑ j ∈ s.erase i, (G j x/4-H j x))
    have hf : Later G H S T i F := by
      intro x y hxy
      unfold F
      congr 1
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      obtain ⟨h₁,h₂⟩ := hxy j (hs hj') (ht i hi j hj' (lt_of_le_of_ne (hm j hj') hne.symm))
      rw [h₁,h₂]
    refine le_trans (le_of_eq (Q.congr ?_)) ((h.step (hs hi) F (fun _ => (exp_pos _).le) hf).trans hh)
    intro x _
    rw [← add_sum_erase _ _ hi,exp_add]

theorem ReverseComparison.transfer (ht : 0 < T) (hd : 0 < D)
    (hP : ∀ f : A → ℝ, (∀ x, 0 ≤ f x) → P.mean f ≤ D*Q.mean f) :
    ∑ i ∈ S, P.mean (G i) ≤ 4*((∑ i ∈ S, P.mean (H i)) + T*log D) := by
  let f := fun i => P.mean (G i)/4 - P.mean (H i)
  have hh (r : ℕ) : (∑ i ∈ residue S T r, f i) ≤ log D := by
    have he := h.moment (filter_subset _ _) (residue_spaced S T r)
    have hx := mean_log P hd ((hP _ (fun _ => (exp_pos _).le)).trans
      (mul_le_of_le_one_right hd.le he))
    rw [P.sum] at hx
    simp only [div_eq_mul_inv,P.minus,P.scale_right] at hx
    simpa only [f,residue,div_eq_mul_inv] using hx
  have hu := sum_le_sum (s := range T) (fun r _ => hh r)
  unfold residue at hu
  rw [sum_fiberwise_of_maps_to (s := S) (t := range T) (g := fun i => i%T)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ ht)) f,sum_const,card_range,nsmul_eq_mul] at hu
  unfold f at hu
  rw [sum_sub_distrib,← sum_div] at hu
  linarith

end LinearCycles.Cuts
end
