module

public import LinearCycles.MixedScale
public import LinearCycles.EndProduct

/-! Pair and end loads available in a round, with the resulting bound on the contribution of two weak visits. -/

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
variable [Fintype V]
variable {g₂ : V → ℝ} {x₀ y₀ : V}

structure Interactive (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (Λ : ∀ i, Law (Option (Ω i))) (A : ℝ) (N : ℕ) (p θ : ℝ) : Prop
    extends S.Prepared D B W Λ A N p θ where
  mixed : MixedScale A N
  short : D.Short N
  lower : p * dust N ≤ θ
  pairs : ∀ v z, D.jointLoad Λ v z ≤ θ * exp (-S.metric.dist v z) + 6*p*S.fog
  ends : ∀ v, D.endLoad Λ v ≤ 2*p*pinCap N

theorem Controlled.interactive (hg : S.Controlled N p c M) (hk : goal N/2 ≤ phase N p k)
    (hc : S.Affordable D (S.board N p c M k Z) s.item N) (hf : S.FarBound D s)
    (ht : D.Pins T N) (hs : D.Principal T S.metric N p (c*S.multiplier) S.fog k s)
    (ha : D.Trial s p) (hgeo : S.Geometry D A) (hi : S.height = topIndex N)
    (hn : MixedScale A N) (hl : ∀ q, ((D.foot q).card:ℝ) ≤ A*N)
    (hp : p ≤ trialRate N 2100) (hd : D.Short N) :
    S.Interactive D (S.board N p c M k Z) s.item ha.law A N p (theta N p (c*S.multiplier) k) := by
  refine ⟨hg.prepared hk hc hf ht hs ha hgeo hi hn.moment hl hp,hn,hd,?_,
    ha.pair_load hg.1 hs,ha.end_visits hs.ends ht⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (by norm_num) hg.1.nn) (hg.1.phase_range _).1)) hg.1.positive.le

namespace Interactive
variable (hi : S.Interactive D B W Λ A N p θ)
include hi
omit [DecidableEq I]

theorem weak_zero (hb : S.LocalVector D g₁ y₀ h) (hx : ¬ S.accessible D q y₀) :
    D.endCommon Λ (S.listVector D B W q) g₁ = 0 := by
  refine endCommon_zero Λ fun i v z hv hz he hf => ?_
  obtain ⟨x,hx',hd⟩ := hi.toPrepared.list_support he
  exact hx ⟨x,hx',v,z,hd,Or.inr ⟨i,hv,hz⟩,(hb.support _ hf).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb.upper) (by norm_num))⟩

theorem weak_bound (hb : S.LocalVector D g₁ y₀ h) (q : Item Ω) :
    D.endCommon Λ (S.listVector D B W q) g₁ ≤ θ * psi h ^ 4 *
      (if S.accessible D q y₀ then light N else 0) := by
  split
  next =>
    have hp := hi.intensity.trans hi.rate
    have hu := listCap_nn hi.geo.growth.large S.height
    refine (endCommon_le hi.short (hi.toPrepared.list_peak q) hu hb.nn hi.ends).trans ?_
    refine le_trans (b := endCount N * listCap A S.height * (2*p*pinCap N * scaleCost S.height))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hb.mass.trans (scale_mono hb.upper)) (by unfold pinCap; positivity))
        (by unfold endCount; positivity)) ?_
    rw [hi.high]
    exact hi.mixed.product hp hi.lower (hb.upper.trans_eq hi.high)
  next hx => rw [hi.weak_zero hb hx,mul_zero]

end Interactive
end Scheme

end LinearCycles.ListChoice
end
