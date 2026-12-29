module

public import LinearCycles.ComparisonCut
public import LinearCycles.GuardLocation
public import LinearCycles.MetricLocality

/-! For every comparison list the same local representative works for every supported word of every core through the root. A single entry site can also serve as a root for the individual tests. -/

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
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards Law
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M) (hu : U.card ≤ s.size^2)

namespace Core
variable (b : s.Core)

theorem some_site : ∃ v, b.sites.site v ≠ 0 := by
  obtain ⟨o,ho⟩ := b.sites.law.positive_atom
  let i : Place s.p := (b.left,⟨0,by omega⟩)
  have hi : i ∈ b.sites.slots := mem_product.mpr ⟨mem_Ico.mpr
    ⟨le_rfl,Nat.lt_sub_of_add_lt b.bounds.2.2.1⟩,mem_univ _⟩
  exact ⟨_,site_nonzero ho ⟨i,hi,rfl⟩⟩

theorem remote {w : V} (hw : w ∉ s.nearSites v) (hv : b.sites.site v ≠ 0)
    {o : b.words} (ho : b.sites.law.mass o ≠ 0)
    {j : Place s.p} (hj : j ∈ b.sites.slots) :
    best (walkMetric ht e s.p s.w) w (b.sites.visit o j) < exp (-(s.size:ℝ)) := by
  refine lt_of_not_ge fun hh => hw (mem_around.mpr ?_)
  have h₀ := local_metric s.valid ht e s.p.radius s.p.horizon s.p.tags hh
  have h₁ := (reverse_underlying (b.site_near hv)).trans (b.visit_near ho hj)
  refine (h₁.trans (reverse_underlying h₀)).mono ?_
  have h₂ := s.longest.range
  have h₃ := Nat.mul_le_mul_left s.size
    (by omega : s.p.radius+3 ≤ (s.p.radius+1)+(s.p.radius+1)+(s.p.radius+1))
  unfold radius walkRange
  unfold walkRange at h₂
  simp only [Nat.mul_add] at h₂ h₃ ⊢
  omega

end Core

def momentSlope (ω t : ℝ) := min (t/2) (log 2 / softCost ω)

theorem slope_pos (hw : 0 < ω) (ht : 0 < t) : 0 < momentSlope ω t :=
  lt_min (half_pos ht) (div_pos (log_pos (by norm_num)) (softCost_pos hw))

include a ht' hv hu in
theorem local_bonus (v : V) :
    ∃ A ∈ comparisons (walkMetric ht e s.p s.w) M s.size (s.nearSites v),
      ∀ b : s.Core, b.sites.site v ≠ 0 → ∀ o, b.sites.law.mass o ≠ 0 →
        b.bonus ω (2*momentSlope ω t) U z o ≤ 2 * b.bonus ω t A Prod.snd o := by
  obtain ⟨A,ha,he⟩ := comparison_cut (I' := Place s.p) ht'.range.1
    (by exact_mod_cast (by have := s.size_two; omega : 1 ≤ s.size)) hv hu (s.nearSites v)
  refine ⟨A,ha,fun b hb o ho => ?_⟩
  have hl : b.sites.slots.card ≤ s.size^2 := by
    exact_mod_cast a.sites.slots (b.block.prepared (s.live _) a.sites (s.length_le _) b.frame).count
  have hh := he b.sites.slots (b.sites.visit o) hl fun _ _ hi _ hj => b.remote hi hb ho hj
  unfold Core.bonus gain
  have hw := softCost_pos ht'.range.1
  have hr := slope_pos ht'.range.1 ht'.pos
  have hh' := mul_le_mul_of_nonneg_left hh hr.le
  rw [mul_add] at hh'
  have hc : momentSlope ω t * softCost ω ≤ log 2 := (le_div_iff₀ hw).mp (min_le_right _ _)
  have hn : 0 ≤ overlapSum (walkMetric ht e s.p s.w) ω A Prod.snd b.sites.slots (b.sites.visit o) :=
    sum_nonneg fun _ _ => softHits_nn _ _ _ _ _
  nth_rw 1 [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_log (by norm_num : (0:ℝ) < 2)).le (exp_pos _).le)
  rw [← exp_add,exp_le_exp,add_comm (log 2)]
  exact hh'.trans (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hn) hc)

end Selection

end LinearCycles.Pieces
end
