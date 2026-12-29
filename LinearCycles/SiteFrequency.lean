module

public import LinearCycles.ExteriorVisit

/-! Actual outside slots are seen with probability one. Everywhere else the full-word probability dominates the probability of a core visit. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
variable {s} {v v' : V}
open Guards Cuts Extraction Encounters Sampling.Returns
open Sites
variable {D₂ : ℕ}
namespace Core
variable (b : s.Core) {o : b.words} {a : Place s.p}

theorem slot_subset : b.sites.slots ⊆ coreSlots s.p b.R 1 0 := by
  intro a ha
  have he : 1 ≤ b.left := le_trans (Nat.succ_pos _) b.bounds.1
  have hl : b.left ≤ a.1 ∧ a.1 < b.R-b.right := mem_Ico.mp (mem_product.mp ha).1
  exact mem_product.mpr ⟨mem_Ico.mpr (by omega),mem_univ _⟩

theorem site_frequency (v : V) : b.sites.site v ≤ b.frequency v := by
  refine b.sites.law.mono fun o => ?_
  unfold wholeHit throughSite
  split
  next h =>
    obtain ⟨a,ha,he⟩ := h
    exact (ite_eq_left ⟨a,b.slot_subset ha,he⟩).ge
  split <;> norm_num

theorem outer_frequency (ho : o ∈ b.key.val.2) (ha : 1 ≤ a.1) (ha' : a.1 < b.R)
    (hx : a ∉ b.sites.slots) : b.frequency (coreMap ht e b.frame o a) = 1 := by
  refine Eq.trans ?_ (b.sites.law.mean_const 1)
  refine b.sites.law.congr fun z hz => ?_
  exact ite_eq_left ⟨a,mem_product.mpr ⟨mem_Ico.mpr ⟨ha,ha'⟩,mem_univ _⟩,
    b.exterior_eq (b.supported hz).1 ho ha' hx⟩

theorem frequent_slot (ho : 0 < b.sites.start s.size D₂ o) (ha : a ∈ b.sites.slots)
    (hb : ¬b.sites.bulk s.size D₂ (b.sites.visit o a)) :
    cutoff s.size (3*D₂) ≤ b.frequency (b.sites.visit o a) :=
  (b.sites.detect ho ha hb).2.trans ((b.sites.point_le_site ha _).trans (b.site_frequency _))

end Core

theorem cutoff_unit (s : Selection ht e α ε C B u) (D : ℕ) : cutoff s.size D ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ s.size by have := s.size_two; omega)))

end Selection

end LinearCycles.Pieces
end
