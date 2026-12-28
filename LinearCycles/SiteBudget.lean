module

public import LinearCycles.SiteLaw

/-! A site with appreciable visit probability receives at least half of that probability from end slots. This bounds the total mass without counting vertices in metric balls. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

namespace Family
variable (F : Family Ω I V)

def DeepBound (τ : ℝ) := ∀ a ∈ F.deep, ∀ v, F.point a v ≤ τ

variable {F}
omit [Fintype V] in
theorem DeepBound.ends (h : F.DeepBound τ) (ht : 0 ≤ τ) (hc : F.slots.card * τ ≤ δ/2)
    (hv : δ ≤ F.site v) :
    F.site v ≤ 2 * ∑ a ∈ F.slots \ F.deep, F.point a v := by
  have hh : ∑ a ∈ F.deep, F.point a v ≤ δ/2 := by
    refine (sum_le_sum fun a ha => h a ha v).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card F.inside)) ht).trans hc
  have he := F.site_le v
  rw [← sum_sdiff F.inside] at he
  linarith

theorem DeepBound.total (h : F.DeepBound τ) (ht : 0 ≤ τ) (hc : F.slots.card * τ ≤ δ/2)
    (hs : S ⊆ F.likely δ) :
    ∑ v ∈ S, F.site v ≤ 2 * ((F.slots \ F.deep).card:ℝ) := by
  refine (sum_le_sum fun v hv => h.ends ht hc (F.mem_likely.mp (hs hv))).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (sum_le_sum fun a _ => F.point_bound a S).trans_eq (by simp)

theorem DeepBound.count (h : F.DeepBound τ) (ht : 0 ≤ τ) (hc : F.slots.card * τ ≤ δ/2)
    (hs : S ⊆ F.likely δ) (hp : ∀ v ∈ S, ρ ≤ F.site v) :
    S.card * ρ ≤ 2 * ((F.slots \ F.deep).card:ℝ) := by
  exact le_trans (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hp) (h.total ht hc hs)

end Family

end LinearCycles.Sites
end
