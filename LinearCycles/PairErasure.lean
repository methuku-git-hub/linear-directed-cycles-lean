module

public import LinearCycles.GlobalErasure

/-! Apply the global-column estimate to excess premium weight and to an excessive total through a distant ordered pair. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}

def Roots (L : Limits I V) (D : Lists I V Ω) (Γ : I → ℝ) (W : Item Ω → ℝ) :=
  ∀ v, weighted Γ W (pairRows D (v,v)) ≤ (L.size:ℝ)^(2*L.power)

def Distant (S : Scheme V) (D : Lists I V Ω) (W : Item Ω → ℝ) :=
  ∀ v z, S.horizon < S.metric.dist v z →
    (∑ q ∈ pairRows D (v,z), W q) ≤ remoteFloor S

omit [DecidableEq I] in
theorem Distant.bound (hh : Distant S D s.item) : S.FarBound D s := by
  intro v z hd
  rw [← pair_sum]
  exact hh v z hd

omit [DecidableEq I] in
theorem Roots.mono (ht : L.Roots D Γ W) (hg : ∀ i, 1 ≤ Γ i) (hh : ∀ q, W' q ≤ W q) :
    L.Roots D Γ W' :=
  fun v => (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hh q)
    (zero_le_one.trans (hg _))).trans (ht v)

omit [DecidableEq I] in
theorem Distant.mono (ht : Distant S D W) (hh : ∀ q, W' q ≤ W q) : Distant S D W' :=
  fun v z hd => (sum_le_sum fun q _ => hh q).trans (ht v z hd)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem floor_one (S : Scheme V) : remoteFloor S ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [S.horizon_nn])

namespace Fixed
variable (hf : Fixed B Γ Y ρ₀) (hw : ∀ q, 0 ≤ W q)
    (hs : L.Sites D W) (hu : L.Adequate S D)
include hf hw hs hu

theorem erase_root (he : (L.size:ℝ)^(2*L.power) < weighted Γ W (pairRows D (v,v))) (i : I) :
    L.total S D B Γ Y ρ₀ (trim (pairRows D (v,v)) W) i ≤ L.total S D B Γ Y ρ₀ W i := by
  have hh := ((floor_one S).trans (one_le_pow₀ L.large)).trans he.le
  refine hf.erase_global hw hs hu (v := v) ?_ hh ?_ i
  · intro q hq
    obtain ⟨_,h,hv,_⟩ := mem_filter.mp hq
    exact ⟨h,hv⟩
  intro q hq t ht
  have hl := L.root_le S (mem_filter.mp hq).2 (mem_filter.mp ht).2
  have hp : 0 < (L.size:ℝ) := zero_lt_one.trans_le L.large
  have he' : trialRate L.size (2*L.power) * (L.size:ℝ)^(2*L.power) = 1 :=
    one_div_mul_cancel (by positivity)
  exact he'.ge.trans (mul_le_mul hl he.le (by positivity) (L.global_nn _ _ _ _))

theorem erase_far (hd : S.horizon < S.metric.dist v z)
    (he : remoteFloor S < ∑ q ∈ pairRows D (v,z), W q) (i : I) :
    L.total S D B Γ Y ρ₀ (trim (pairRows D (v,z)) W) i ≤ L.total S D B Γ Y ρ₀ W i := by
  have hh := he.le.trans (weighted_lower hf.premium hw _)
  refine hf.erase_global hw hs hu (v := v) ?_ hh ?_ i
  · intro q hq
    obtain ⟨_,h,hv,_⟩ := mem_filter.mp hq
    exact ⟨h,hv⟩
  intro q hq t ht
  have hl := L.far_le hd (mem_filter.mp hq).2 (mem_filter.mp ht).2
  have he' : exp (100*S.horizon) * remoteFloor S = 1 := by
    rw [remoteFloor,← exp_add,add_neg_cancel,exp_zero]
  exact he'.ge.trans (mul_le_mul hl hh (exp_pos _).le (L.global_nn _ _ _ _))

end Fixed
end Limits

end LinearCycles.ListChoice
end
