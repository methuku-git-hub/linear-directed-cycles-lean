module

public import LinearCycles.StationaryPairs

/-! The probability of visiting a site counts it only once. Expected numbers of visits bound these probabilities and retain the slot-by-slot information. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

structure Family (Ω I V : Type) [Fintype Ω] where
  law : Law Ω
  slots : Finset I
  deep : Finset I
  inside : deep ⊆ slots
  visit : Ω → I → V

namespace Family
variable (F : Family Ω I V)

def site (v : V) := F.law.mean fun o => throughSite F.slots (F.visit o) v
def point (a : I) (v : V) := F.law.mean fun o => atVertex v (F.visit o a)
def likely (δ : ℝ) := univ.filter fun v => δ ≤ F.site v

omit [Fintype V] in
theorem site_unit (v : V) : 0 ≤ F.site v ∧ F.site v ≤ 1 :=
  ⟨F.law.ge_zero fun _ => (throughSite_unit _ _ _).1,
    (F.law.mono (g := fun _ => 1) fun _ => (throughSite_unit _ _ _).2).trans_eq
      (F.law.mean_const _)⟩

omit [Fintype V] in
theorem point_unit (a : I) (v : V) : 0 ≤ F.point a v ∧ F.point a v ≤ 1 :=
  F.law.prob_range fun o => F.visit o a = v

omit [Fintype V] in
theorem point_le_site (ha : a ∈ F.slots) (v : V) : F.point a v ≤ F.site v := by
  refine F.law.mono fun o => ?_
  by_cases h : F.visit o a = v
  · have hh : ∃ a ∈ F.slots, F.visit o a = v := ⟨a,ha,h⟩
    simp [atVertex,throughSite,h,hh]
  rw [atVertex,ite_eq_right h]
  exact (throughSite_unit _ _ _).1

omit [Fintype V] in
theorem site_le (v : V) : F.site v ≤ ∑ a ∈ F.slots, F.point a v := by
  simp only [point,← Law.sum]
  exact F.law.mono fun o => throughSite_le _ _ _

theorem point_sum (a : I) : ∑ v, F.point a v = 1 := by
  simp [point,← Law.sum,atVertex]

theorem point_bound (a : I) (S : Finset V) : ∑ v ∈ S, F.point a v ≤ 1 := by
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun v _ _ => (F.point_unit a v).1).trans_eq (F.point_sum a)

theorem site_bound (S : Finset V) : ∑ v ∈ S, F.site v ≤ F.slots.card := by
  refine (sum_le_sum fun v _ => F.site_le v).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun a _ => F.point_bound a S).trans_eq ?_
  simp

@[simp] theorem mem_likely : v ∈ F.likely δ ↔ δ ≤ F.site v := by simp [likely]

theorem likely_card : ((F.likely δ).card:ℝ) * δ ≤ F.slots.card := by
  refine le_trans ?_ (F.site_bound (F.likely δ))
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum fun v (hv : v ∈ F.likely δ) => F.mem_likely.mp hv)

end Family

end LinearCycles.Sites
end
