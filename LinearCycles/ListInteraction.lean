module

public import LinearCycles.SourceSum

/-! The intersection statistic uses the fixed end sets, including sets belonging to departed families. Only sites of the second list are counted in the additional term. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
open Filter
variable {g₂ : V → ℝ} {x₀ y₀ : V}
    {σ : V ⊕ Key V} {ω : ℕ → ℝ}

def accessible (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (y : V) :=
  ∃ x ∈ D.foot q, ∃ v z, S.metric.dist x v ≤ 4*S.height ∧
    (v = z ∨ ∃ i, v ∈ D.ends i ∧ z ∈ D.ends i) ∧ S.metric.dist y z ≤ 4*S.height

def closeSet [Fintype V] (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) :=
  univ.filter (S.accessible D q)

def light (N : ℕ) := (N:ℝ)^(-(2:ℝ)/10000)

def siteSum (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (y : V) :=
  ∑ v ∈ D.foot q, psi (S.metric.dist v y)

def siteCost (S : Scheme V) (D : Lists I V Ω) (N : ℕ) (q : Item Ω) (y : V) :=
  S.siteSum D q y + if S.accessible D q y then light N else 0

def interaction (S : Scheme V) (D : Lists I V Ω) (N : ℕ) (q q' : Item Ω) :=
  ∑ y ∈ D.foot q', S.siteCost D N q y

def listCap (A : ℝ) (H : ℕ) := (1+A)*(A*(4*H))

omit [DecidableEq I]

section
omit [Fintype I] [∀ i, Fintype (Ω i)]

theorem siteSum_nn (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (y : V) :
    0 ≤ S.siteSum D q y := sum_nonneg fun _ _ => psi_range.1.le

theorem siteCost_nn (S : Scheme V) (D : Lists I V Ω) (N : ℕ) (q : Item Ω) (y : V) :
    0 ≤ S.siteCost D N q y := by
  refine add_nonneg (S.siteSum_nn _ _ _) ?_
  unfold light
  split <;> positivity

theorem interaction_nn (S : Scheme V) (D : Lists I V Ω) (N : ℕ) (q q' : Item Ω) :
    0 ≤ S.interaction D N q q' := sum_nonneg fun _ _ => S.siteCost_nn D N q _

theorem interaction_eq [Fintype V] (S : Scheme V) (D : Lists I V Ω) (N : ℕ) (q q' : Item Ω) :
    S.interaction D N q q' =
      (∑ v ∈ D.foot q, ∑ z ∈ D.foot q', psi (S.metric.dist v z)) +
        light N * (D.foot q' ∩ S.closeSet D q).card := by
  simp only [interaction,siteCost,siteSum,sum_add_distrib]
  rw [sum_comm,← sum_filter,sum_const,nsmul_eq_mul,mul_comm (light N)]
  simp [closeSet,inter_filter]

end
variable [Fintype V]
namespace Prepared
variable (hrd : S.Prepared D B W Λ A N p θ)
include hrd

theorem list_peak (q : Item Ω) (v : V) :
    S.listVector D B W q v ≤ listCap A S.height := by
  let f := fun z => if S.metric.dist v z ≤ 4*S.height then (1:ℝ) else 0
  have hh : 1 ≤ (4:ℝ)*S.height := by linarith only [level_one hrd.geo.order.top]
  have ha : 0 < A := by linarith only [hrd.geo.growth.large]
  have hw : ∀ z, 0 ≤ f z := by intro z; unfold f; split <;> norm_num
  have he := hrd.geo.growth.bound q v _ hh
  have hf : (∑ z ∈ D.foot q, f z) ≤ A*(4*S.height) := by
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact he
  rw [list_sources]
  refine le_trans (b := ∑ σ ∈ S.sources D q, psi (depth σ) ^ 4 * f (origin σ))
    (sum_le_sum fun σ hs => ?_) ((hrd.geo.growth.decay_sum hw q).trans
      (mul_le_mul_of_nonneg_left hf (by positivity)))
  have hu := hrd.source hs
  by_cases hn : S.coeff D B W σ v = 0
  · rw [hn]
    exact mul_nonneg (pow_nonneg psi_range.1.le _) (hw _)
  have hb : S.metric.dist v (origin σ) ≤ 4*S.height := by
    rw [S.metric.symm]
    exact (hu.support v hn).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu.upper) (by norm_num))
  simpa only [f,hb,↓reduceIte,mul_one] using hu.peak v

theorem list_support (hv : S.listVector D B W q v ≠ 0) :
    ∃ x ∈ D.foot q, S.metric.dist x v ≤ 4*S.height := by
  rw [list_sources] at hv
  obtain ⟨σ,hs,he⟩ := exists_ne_zero_of_sum_ne_zero hv
  have hu := hrd.source hs
  exact ⟨_,origin_mem hs,(hu.support v he).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu.upper) (by norm_num))⟩

end Prepared
end Scheme

end LinearCycles.ListChoice
end
