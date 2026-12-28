module

public import LinearCycles.SiteTypes

/-! Cardinality bounds, total end mass and the cost of the initial restrictions. No conditional law is normalized again after the discard. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

variable {D₂ : ℕ} {F : Family Ω I V}

namespace Family
variable (h : F.Prepared M D₂ N)
include h

theorem Prepared.loss :
    1 - ∑ o, F.start N D₂ o ≤ cutoff N (2*D₂-3) := by
  exact (h.small.loss (by unfold cutoff; positivity) (cutoff N D₂)).trans
    (h.scale.pairs h.count F.likely_card)

theorem Prepared.size (hl : ∀ v ∈ S, cutoff N D ≤ F.site v) : S.card ≤ N^(D+2) := by
  have hp := h.scale.pos
  have hh : (S.card:ℝ)*cutoff N D ≤ (N:ℝ)^2 := by
    refine le_trans ?_ ((F.site_bound S).trans (h.scale.slots h.count))
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hl)
  rw [cutoff,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm,← pow_add] at hh
  exact_mod_cast hh

theorem Prepared.weak_size (D : ℕ) : (F.weak N D).card ≤ N^(D+2) :=
  h.size fun _ hv => (F.mem_weak.mp hv).1

theorem Prepared.middle_size : (F.middle N D₂).card ≤ N^(D₂+2) :=
  h.size fun _ hv => (F.mem_middle.mp hv).1

theorem Prepared.total (hl : S ⊆ F.likely (cutoff N D₂)) :
    ∑ v ∈ S, F.site v ≤ inflation N := by
  refine (h.small.total (by unfold cutoff; positivity) (h.scale.thin h.count) hl).trans ?_
  have he : ((F.slots \ F.deep).card:ℝ) ≤ 2*(deepWidth N:ℝ)*M := by exact_mod_cast h.ends
  linarith only [he,h.scale.ends]

theorem Prepared.charges : ∑ v, F.charge N D₂ v ≤ (N:ℝ)^((1:ℝ)/10000) := by
  have he : ∑ v, F.charge N D₂ v = inflation N * ∑ v ∈ F.middle N D₂, F.site v := by
    rw [Finset.mul_sum]
    simp only [charge,← sum_filter,show univ.filter (fun v => v ∈ F.middle N D₂) =
      F.middle N D₂ by ext; simp]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (h.total (S := F.middle N D₂) sdiff_subset)
    (by unfold inflation; positivity : 0 ≤ inflation N)).trans_eq ?_
  rw [inflation,← rpow_add h.scale.pos]
  norm_num

omit [Fintype V] in
theorem Prepared.level : cutoff N D₂ ≤ reserveLevel N := by
  have hh : (1:ℝ)/100 ≤ D₂ := by
    have hd : (2:ℝ) ≤ D₂ := by exact_mod_cast h.scale.degree
    linarith
  rw [cutoff,reserveLevel,← rpow_natCast]
  apply inv_anti₀ (by have := h.scale.pos; positivity)
  exact rpow_le_rpow_of_exponent_le (by linarith [h.scale.two]) hh

theorem Prepared.reserved_size :
    ((F.reserved N).card:ℝ) ≤ (N:ℝ)^((201:ℝ)/20000) := by
  have hp := h.scale.pos
  have hl (v) (hv : v ∈ F.reserved N) := (F.mem_reserved.mp hv).le
  have hh : (F.reserved N).card * reserveLevel N ≤ inflation N := by
    refine le_trans ?_ (h.total (S := F.reserved N)
      (fun v hv => F.mem_likely.mpr (h.level.trans (hl v hv))))
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hl
  rw [reserveLevel,← div_eq_mul_inv,div_le_iff₀ (by positivity),inflation,← rpow_add hp] at hh
  norm_num at hh
  exact hh

end Family

end LinearCycles.Sites
end
