module

public import LinearCycles.ArcCount
public import LinearCycles.ArcZone
public import LinearCycles.ListEvent

/-! The combined color and loss test uses only labels and internal seeds on the neighboring arcs. Its tail permits any fixed positive rank bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable (D : Rules (Arc V) (Outcome X A)) {x : Draw X A}

def listFails (a : Rates p J) (M : Finset (Arc V)) (D : Rules (Arc V) (Outcome X A))
    (k : ℕ) (T : ℝ) (x : Draw X A) :=
  (inaccurate X a M false T x ∨ inaccurate X a M true T x) ∨
    risk D.uses D.fee (member M) (T/1000) ((k:ℝ)^2) x

omit [Fintype A] in
theorem list_local (hd : D.reads zone) (k : ℕ) (T : ℝ) (x y : Draw X A)
    (he : Agree (zone (scope M D.uses)) x y) :
    listFails a M D k T x ↔ listFails a M D k T y := by
  have h : Agree M (choices x) (choices y) := fun j hj =>
    he (.inl j) ((mem_zone _).mpr (singleton_subset_iff.mpr (mem_union_left _ hj)))
  have h' : Agree (Allocation.neighborhood D.uses (fun i => zone (D.uses i)) (member M)) x y := by
    intro i hi
    obtain ⟨t,ht,hz⟩ := mem_biUnion.mp hi
    exact he i (zone_mono (fun j hj => mem_union_right _ (mem_biUnion.mpr ⟨t,ht,hj⟩)) hz)
  unfold listFails inaccurate
  rw [color_local (color X false) M _ _ h,color_local (color X true) M _ _ h,
    risk_local D.uses (fun i => zone (D.uses i)) D.fee (member M) hd _ _ x y h']

theorem list_tail (hd : D.reads zone) (hk : 0 < k) (ht : 0 < T)
    (hμ : ∀ d, meanCount X a M d ≤ T)
    (he : ∑ b ∈ M, D.expected (sample P a) b ≤ T/10000) :
    (independent (sample P a)).prob (listFails a M D k T) ≤
      5 * exp (-(T/(50000*(k:ℝ)^2))) := by
  have h₁ : ∀ j, 0 ≤ member M j := by intro j; unfold member; split <;> norm_num
  have h₂ := risk_prob D.uses (sample P a) (fun i => zone (D.uses i)) D.fee (member M) D.nn hd
    (fun _ _ => zone_disjoint) h₁ (by positivity : 0 < T/1000) (by positivity : 0 < (k:ℝ)^2)
    (by rw [member_sum,show T/1000/10 = T/10000 by ring]; exact he)
  have h₃ (d) := color_tail P a M d ht (hμ d)
  have hc : exp (-(T/50000)) ≤ exp (-(T/(50000*(k:ℝ)^2))) := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [exp_le_exp,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith)
  have h₄ : exp (-(T/1000 / (2*(k:ℝ)^2))) ≤ exp (-(T/(50000*(k:ℝ)^2))) := by
    rw [exp_le_exp,neg_le_neg_iff,div_div]
    exact div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith)
  refine ((independent (sample P a)).prob_union _ _).trans ?_
  refine (add_le_add (((independent (sample P a)).prob_union _ _).trans
    (add_le_add (h₃ false) (h₃ true))) (h₂.trans h₄)).trans ?_
  linarith only [hc]

end LinearCycles.Sampling
end
