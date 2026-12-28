module

public import LinearCycles.SiteBudget

/-! Discard lists with a likely site deep inside or at a slot where its point probability is too small. The original weights are left unchanged on the survivors. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

namespace Family
variable (F : Family Ω I V)

def unsafeAt (τ : ℝ) (a : I) (v : V) := a ∈ F.deep ∨ F.point a v < τ

def usable (δ τ : ℝ) (o : Ω) :=
  ∀ a ∈ F.slots, F.visit o a ∈ F.likely δ → ¬ F.unsafeAt τ a (F.visit o a)

def retained (δ τ : ℝ) (o : Ω) := if F.usable δ τ o then F.law.mass o else 0

theorem retained_unit (δ τ : ℝ) (o : Ω) :
    0 ≤ F.retained δ τ o ∧ F.retained δ τ o ≤ F.law.mass o := by
  unfold retained
  split
  · exact ⟨F.law.nonneg _,le_rfl⟩
  exact ⟨le_rfl,F.law.nonneg _⟩

variable {F}
theorem safe_visits {o : Ω} (ho : 0 < F.retained δ τ o)
    (ha : a ∈ F.slots) (hv : δ ≤ F.site (F.visit o a)) :
    a ∉ F.deep ∧ τ ≤ F.point a (F.visit o a) := by
  have he : F.usable δ τ o := by
    by_contra h
    simp [retained,h] at ho
  simpa only [unsafeAt,not_or,not_lt] using he a ha (F.mem_likely.mpr hv)

theorem deep_bulk {o : Ω} (ho : 0 < F.retained δ τ o) (ha : a ∈ F.deep) :
    F.site (F.visit o a) < δ := by
  by_contra! h
  exact (safe_visits ho (F.inside ha) h).1 ha

theorem DeepBound.loss (h : F.DeepBound τ) (ht : 0 ≤ τ) (δ : ℝ) :
    1 - ∑ o, F.retained δ τ o ≤ (F.slots.card:ℝ) * (F.likely δ).card * τ := by
  let B := fun a => (F.likely δ).filter (F.unsafeAt τ a)
  let G := fun o a v => atVertex v (F.visit o a)
  have hu (o) : F.law.mass o - F.retained δ τ o ≤
      F.law.mass o * (∑ a ∈ F.slots, ∑ v ∈ B a, G o a v) := by
    have hn (a) (_ : a ∈ F.slots) : 0 ≤ ∑ v ∈ B a, G o a v :=
      sum_nonneg fun _ _ => (atVertex_unit _ _).1
    unfold retained
    split
    · rw [sub_self]
      exact mul_nonneg (F.law.nonneg _) (sum_nonneg hn)
    next he =>
      unfold usable at he
      push Not at he
      obtain ⟨a,ha,hv,hh⟩ := he
      rw [sub_zero]
      refine le_mul_of_one_le_right (F.law.nonneg _) (le_trans ?_ (single_le_sum hn ha))
      have hm : F.visit o a ∈ B a := mem_filter.mpr ⟨hv,hh⟩
      refine le_trans ?_ (single_le_sum (f := G o a) (fun _ _ => (atVertex_unit _ _).1) hm)
      simp [G,atVertex]
  have ha (a) (_ : a ∈ F.slots) :
      F.law.mean (fun o => ∑ v ∈ B a, G o a v) ≤ (F.likely δ).card * τ := by
    rw [Law.sum]
    have he (v) (hv : v ∈ B a) : F.law.mean (fun o => G o a v) ≤ τ := by
      rcases (mem_filter.mp hv).2 with hd|hd
      · exact h a hd v
      exact hd.le
    refine (sum_le_sum he).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) ht
  rw [← F.law.norm,← sum_sub_distrib]
  refine (sum_le_sum fun o _ => hu o).trans ?_
  change F.law.mean (fun o => ∑ a ∈ F.slots, ∑ v ∈ B a, G o a v) ≤ _
  rw [Law.sum]
  exact (sum_le_sum ha).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_assoc])

end Family

end LinearCycles.Sites
end
