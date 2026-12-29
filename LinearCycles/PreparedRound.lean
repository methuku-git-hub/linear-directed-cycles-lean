module

public import LinearCycles.TailScale

/-! Specialize both insertion estimates to a round with the prescribed height. The trial hypotheses provide the intensity bound and the comparison prices give fading. -/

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

structure Prepared (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (Λ : ∀ i, Law (Option (Ω i))) (A : ℝ) (N : ℕ) (p θ : ℝ) : Prop where
  geo : S.Geometry D A
  high : S.height = topIndex N
  size : MomentScale A N
  length : ∀ q, ((D.foot q).card:ℝ) ≤ A*N
  board : B.Admissible
  weight : ∀ q, 0 ≤ W q
  fade : ∀ a, S.valid a → S.Fading D B W a
  load : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ
  intensity : 0 ≤ θ
  rate : θ ≤ p
  small : p ≤ trialRate N 2100

theorem Controlled.prepared (hg : S.Controlled N p c M) (hk : goal N/2 ≤ phase N p k)
    (hc : S.Affordable D (S.board N p c M k Z) s.item N) (hf : S.FarBound D s)
    (ht : D.Pins T N) (hs : D.Principal T S.metric N p (c*S.multiplier) S.fog k s)
    (ha : D.Trial s p) (hgeo : S.Geometry D A) (hi : S.height = topIndex N)
    (hn : MomentScale A N) (hl : ∀ q, ((D.foot q).card:ℝ) ≤ A*N)
    (hp : p ≤ trialRate N 2100) :
    S.Prepared D (S.board N p c M k Z) s.item ha.law A N p (theta N p (c*S.multiplier) k) :=
  ⟨hgeo,hi,hn,hl,hg.admissible hk Z,fun _ => s.nonneg _ _,fun _ => hg.fading hk hc hf,
    hs.load hg.1 ht ha,hg.1.theta_nn k,hg.1.theta_le k,hp⟩

namespace Prepared
variable (hrd : S.Prepared D B W Λ A N p θ)
include hrd

omit [DecidableEq I] in
theorem mass : 12 * sumCost A (A*N) S.height ≤ (N:ℝ)^2 := by
  rw [hrd.high]
  exact hrd.size.mass

omit [DecidableEq I] in
theorem list_mass (q : Item Ω) : ∑ v, S.listVector D B W q v ≤ (N:ℝ)^2 := by
  have hh := hrd.geo.list_mass hrd.board hrd.weight hrd.fade (hrd.length q)
  have ht := sum_nonneg (s := univ) fun v _ => list_nn hrd.geo.order hrd.board hrd.weight D q v
  linarith only [hh,ht,hrd.mass]

omit [DecidableEq I] in
theorem tail_mass (a : V × V) : ∑ v, S.tailVector D B W a v ≤ (N:ℝ)^2 := by
  have hp : 0 < A := by linarith only [hrd.geo.growth.large]
  exact (hrd.geo.tail_sum hrd.board hrd.weight hrd.fade (by positivity) hrd.length a).trans hrd.mass

theorem ordinary_second (hi : S.keyed ι) :
    (independent Λ).mean (fun x => (S.inputs D B W (independent Λ) ι x)^2) ≤
      θ * psi ι.2 ^ 15 := by
  refine hrd.geo.second hrd.board hrd.weight hrd.fade hi hrd.load hrd.intensity ?_
  rw [hrd.high]
  exact hrd.size.ordinary hrd.rate hrd.small

theorem distant_second (ha : S.valid a) :
    (independent Λ).mean (fun x => (S.lastInput D B W (independent Λ) a x)^2) ≤
      p * trialRate N 2000 := by
  have hp : 0 < A := by linarith only [hrd.geo.growth.large]
  refine (hrd.geo.tail_second hrd.board hrd.weight hrd.fade ha hrd.load hrd.intensity (by positivity)
    hrd.length hrd.mass).trans ?_
  rw [hrd.high]
  exact hrd.size.tail hrd.intensity hrd.rate hrd.small

end Prepared
end Scheme

end LinearCycles.ListChoice
end
