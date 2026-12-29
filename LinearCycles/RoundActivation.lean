module

public import LinearCycles.ActivationBit

/-! A controlled round with its actual proposal laws. Bound the effect of conditioning on one activation by estimating the shared site probabilities before division by the activation probability. -/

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
variable {q' : Item Ω}


structure Round (S : Scheme V) (D : Lists I V Ω) (B : Board V) (T : I → V → ℝ)
    (A : ℝ) (N : ℕ) (p θ : ℝ) (s : State I V Ω) (ha : D.Trial s p) : Prop
    extends S.Smooth D B s.item ha.law T A N p θ where
  area : EndArea A N
  few : S.FewEnds D N
  exit : ExitScale N
  clock : Clock N p
  capped : D.Capped s T
  bulk : ∀ i ∈ s.waiting, ∀ v ∉ D.ends i, D.site s i v ≤ smallLoad N

theorem Controlled.round (hg : S.Controlled N p c M) (hk : goal N/2 ≤ phase N p k)
    (hc : S.Affordable D (S.board N p c M k Z) s.item N) (hf : S.FarBound D s)
    (ht : D.Pins T N) (hs : D.Principal T S.metric N p (c*S.multiplier) S.fog k s)
    (ha : D.Trial s p) (hgeo : S.Geometry D A) (hi : S.height = topIndex N)
    (hn : EndArea A N) (hl : ∀ q, ((D.foot q).card:ℝ) ≤ A*N)
    (hp : p ≤ trialRate N 2100) (hd : S.FewEnds D N) :
    S.Round D (S.board N p c M k Z) T A N p (theta N p (c*S.multiplier) k) s ha := by
  have hq : A*N ≤ (N:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hn.mixed.moment.length (by positivity)
  have hj := hg.interactive hk hc hf ht hs ha hgeo hi hn.mixed hl hp (hd.short fun q => (hl q).trans hq)
  exact ⟨hj.smooth ha ht hn.charge,hn,hd,hg.1.scale.exit,hg.1.clock,hs.ends,hs.bulk⟩

variable {ha : D.Trial s p}
namespace Round
variable (hr : S.Round D B T A N p θ s ha)
include hr

theorem outside (hv : v ∉ D.ends i) : D.site s i v ≤ smallLoad N := by
  by_cases he : i ∈ s.waiting
  · exact hr.bulk i he v hv
  rw [site_gone D he]
  unfold smallLoad
  positivity

theorem site_bound (i : I) (v : V) : D.site s i v ≤ pinPeak N := by
  by_cases hv : v ∈ D.ends i
  · exact (hr.capped.bound hr.pins hv).trans (hr.pins.peak _ _)
  exact (hr.outside hv).trans hr.exit.small

theorem activation_near (i : I) (v : V) :
    D.jointCharge ha.law (activate Ω i) v ≤ 2*p*endCount N*pinPeak N := by
  have hp := ha.pos
  have hu : 1 ≤ endCount N := one_le_rpow (by linarith only [hr.size.large]) (by norm_num)
  refine (ha.activation_charge i v).trans ((mul_le_mul_of_nonneg_left (hr.site_bound i v)
    (by positivity : 0 ≤ 2*p)).trans ?_)
  rw [mul_assoc (2*p)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by unfold pinPeak; positivity) hu)
    (by positivity)

theorem activation_far (hd : ∀ z ∈ D.ends i, S.horizon < S.metric.dist v z) :
    D.jointCharge ha.law (activate Ω i) v ≤ p * trialRate N 10 := by
  have hp := ha.pos
  have hv : v ∉ D.ends i := by
    intro hz
    have he := hd _ hz
    rw [S.metric.self] at he
    exact (not_lt_of_ge S.horizon_nn) he
  have ht : bulkPeak N = trialRate N 10 := by
    rw [bulkPeak,rpow_neg (by positivity),trialRate,one_div,show (10:ℝ) = ↑(10:ℕ) by norm_num,rpow_natCast]
  refine (ha.activation_charge i v).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hr.outside hv) hp.le,
    mul_le_mul_of_nonneg_left (hr.exit.bulk.trans_eq ht) hp.le]

theorem activation_tally (i : I) (q : Item Ω) :
    9 * (independent ha.law).mean (fun x =>
      D.tally (independent ha.law) (S.listVector D B s.item q) x * onBit (x i)) ≤
        p * hitRate N := by
  have he := (ha.activation_mean i).trans
    (le_mul_of_one_le_right ha.pos.le (by linarith only [hr.size.large] : 1 ≤ (N:ℝ)))
  simpa only [activation_sum] using hr.toSmooth.proximity hr.area hr.few (activation_nn i) he
    (hr.activation_near i) (fun _ => hr.activation_far (i := i)) q

end Round
end Scheme

end LinearCycles.ListChoice
end
