module

public import LinearCycles.SitePowers

/-! Site classifications use the original family probabilities. Weak and medium sites carry the inflated charge and only the medium and bulk sites are strong. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

variable {D₂ : ℕ}

def reserveLevel (N : ℕ) := ((N:ℝ)^((1:ℝ)/100))⁻¹

namespace Family
variable (F : Family Ω I V)

def reserved (N : ℕ) := univ.filter fun v => reserveLevel N < F.site v
def weak (N D : ℕ) := F.likely (cutoff N D) \ F.reserved N
def middle (N D₂ : ℕ) := F.likely (cutoff N D₂) \ F.reserved N
def bulk (N D₂ : ℕ) (v : V) := F.site v < cutoff N D₂
def strong (N D : ℕ) (v : V) := F.site v < cutoff N D
def medium (N D D₂ : ℕ) := F.middle N D₂ \ F.weak N D
def charge (N D₂ : ℕ) (v : V) :=
  if v ∈ F.middle N D₂ then inflation N * F.site v else 0
def start (N D₂ : ℕ) := F.retained (cutoff N D₂) (cutoff N (3*D₂))

structure Prepared (M D₂ N : ℕ) : Prop where
  scale : Scale M D₂ N
  count : F.slots.card ≤ N*M
  ends : (F.slots \ F.deep).card ≤ 2*deepWidth N*M
  small : F.DeepBound (cutoff N (3*D₂))

@[simp] theorem mem_reserved : v ∈ F.reserved N ↔ reserveLevel N < F.site v := by simp [reserved]

@[simp] theorem mem_middle :
    v ∈ F.middle N D₂ ↔ cutoff N D₂ ≤ F.site v ∧ F.site v ≤ reserveLevel N := by
  simp [middle]

@[simp] theorem mem_weak :
    v ∈ F.weak N D ↔ cutoff N D ≤ F.site v ∧ F.site v ≤ reserveLevel N := by
  simp [weak]

@[simp] theorem mem_medium : v ∈ F.medium N D D₂ ↔
    v ∈ F.middle N D₂ ∧ F.strong N D v := by
  simp only [medium,mem_sdiff,mem_weak,mem_middle,strong]
  grind

theorem site_split (N D₂ : ℕ) (v : V) :
    v ∈ F.reserved N ∨ v ∈ F.middle N D₂ ∨ F.bulk N D₂ v := by
  simp only [mem_reserved,mem_middle,bulk]
  grind

theorem start_le (N D₂ : ℕ) (o : Ω) : 0 ≤ F.start N D₂ o ∧ F.start N D₂ o ≤ F.law.mass o :=
  F.retained_unit _ _ _

theorem start_deep {o : Ω} (ho : 0 < F.start N D₂ o) (ha : a ∈ F.deep) :
    F.bulk N D₂ (F.visit o a) := deep_bulk ho ha

theorem detect {o : Ω} (ho : 0 < F.start N D₂ o) (ha : a ∈ F.slots)
    (hv : ¬F.bulk N D₂ (F.visit o a)) :
    a ∉ F.deep ∧ cutoff N (3*D₂) ≤ F.point a (F.visit o a) := safe_visits ho ha (not_lt.mp hv)

end Family

end LinearCycles.Sites
end
