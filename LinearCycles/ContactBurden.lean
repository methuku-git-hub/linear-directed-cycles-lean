module

public import LinearCycles.TurnSurvivors

/-! Clip the unnormalized contact at the switching cutoff. The first allocation bounds its total on every surviving arc. -/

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

def contactCut (N : ℕ) := (N:ℝ)^(-(35:ℝ)/10000)
def partnerRate (N : ℕ) := (N:ℝ)^(-(15:ℝ)/100)
def partnerCap (N : ℕ) := degreeScale N * partnerRate N
def clipped (N : ℕ) (Y : Turn V → V → ℝ) (q t : Turn V) :=
  min (pairCharge ends Y q t) (contactCut N)
def burden (N : ℕ) (A₀ : Finset (Arc V)) (Y : Turn V → V → ℝ) (q : Turn V) :=
  ∑ t ∈ Allocation.inside ends A₀, clipped N Y q t

theorem contact_nn (h : ∀ q v, 0 ≤ Y q v) (q t : Turn V) : 0 ≤ pairCharge ends Y q t := by
  unfold pairCharge
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (h _ _) (h _ _)
  exact le_rfl

theorem contact_div (Y : Turn V → V → ℝ) (hd : D ≠ 0) (q t : Turn V) :
    pairCharge ends (fun i v => Y i v / D) q t * D^2 = pairCharge ends Y q t := by
  unfold pairCharge
  split
  · rw [Finset.sum_mul]
    refine sum_congr rfl fun v _ => ?_
    field_simp
  rw [zero_mul]

theorem clipped_sym (N : ℕ) (Y : Turn V → V → ℝ) (q t : Turn V) :
    clipped N Y q t = clipped N Y t q := by
  unfold clipped pairCharge
  by_cases h : Disjoint (ends q) (ends t)
  · simp only [h,h.symm,ite_true,mul_comm]
  simp [h,show ¬Disjoint (ends t) (ends q) from fun he => h he.symm]

theorem clipped_nn (h : ∀ q v, 0 ≤ Y q v) (q t : Turn V) : 0 ≤ clipped N Y q t :=
  le_min (contact_nn h q t) (by unfold contactCut; positivity)

theorem burden_nn (h : ∀ q v, 0 ≤ Y q v) (q : Turn V) : 0 ≤ burden N A₀ Y q :=
  sum_nonneg fun _ _ => clipped_nn h _ _

def touching (A₀ : Finset (Arc V)) (j : Arc V) :=
  univ.filter fun q => j ∈ ends q ∧ ends q ⊆ A₀

theorem incident_burden (hd : D ≠ 0) (hn : ∀ q v, 0 ≤ Y q v)
    (hp : (∑ q, ∑ t, if j ∈ ends q ∪ ends t ∧ ends q ∪ ends t ⊆ A₀ then
      pairCharge ends (fun i v => Y i v/D) q t else 0) ≤ pairCap N) :
    ∑ q ∈ touching A₀ j, burden N A₀ Y q ≤ pairCap N * D^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (sq_nonneg D))
  simp only [touching,burden,Allocation.inside,Finset.sum_mul,sum_filter,ite_sum_zero,
    ite_mul,zero_mul]
  refine sum_le_sum fun q _ => sum_le_sum fun t _ => ?_
  rw [contact_div Y hd q t]
  have h₁ := contact_nn hn q t
  have h₂ : clipped N Y q t ≤ pairCharge ends Y q t := min_le_left _ _
  simp only [mem_union,union_subset_iff]
  split_ifs <;> first | exact le_rfl | exact h₁ | exact h₂ | tauto

end LinearCycles.Sampling
end
