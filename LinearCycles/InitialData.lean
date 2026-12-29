module

public import LinearCycles.FirstTilt
public import LinearCycles.EndInitial

/-! Unnormalized end budgets and the initial laws. End loads carry a factor from the enlargement of the original site probabilities. -/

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
variable {T : I → V → ℝ} {N K B₁ d D₂ : ℕ} {p y c₀ M₁ : ℝ} {τ : I → ℝ}
  {Z : V × V → ℕ → ℝ} {H : Finset (I × I)} {f : ∀ i, Ω i}
  {s' : State I V Ω} {J : Finset I}
variable {J₀ : ℕ} {u w α β : ℝ} {A : ℝ}
open Filter

def Signals (y : ℝ) (σ : I → ℝ) (i : I) := exp (y*(σ i-1/100))

def FirstBoard (c₀ : ℝ) : Board V := ⟨fun _ _ => 0,c₀,0⟩

structure Start (L : Limits I V) (S : Scheme V) (D : Lists I V Ω)
    (s : State I V Ω) (N K J₀ D₂ : ℕ) (c₀ α : ℝ) : Prop where
  size : L.size = N
  power : L.power = K
  enough : 1000 ≤ tiltCap N
  high : 200 ≤ K
  deep : 100*K ≤ J₀
  wide : J₀ ≤ D₂
  small : c₀ ≤ 1
  floor : 2 ≤ c₀*(N:ℝ)^2
  horizon : 2 * log (N:ℝ) ≤ S.horizon
  ceiling : exp (100*S.horizon) ≤ (N:ℝ)^(25*K)
  short : D.Short N
  ends : ∀ q i, (((D.foot q).filter (· ∈ D.ends i)).card:ℝ) ≤ tiltCap N
  unit : ∀ i, rawAmount s i = 1
  pin : ∀ i v, v ∈ D.ends i → trialRate N D₂ ≤ L.cap i v
  bulk : ∀ i v, v ∉ D.ends i → L.cap i v = trialRate N (D₂/2)
  endLoad : ∀ i v, v ∈ D.ends i → (tiltCap N)^5 * D.site s i v ≤ 4 * L.cap i v
  bulkLoad : ∀ i v, v ∉ D.ends i → D.site s i v ≤ 4 * trialRate N D₂
  pair : ∀ v z, (∑ t ∈ pairRows D (v,z), s.item t) ≤
    c₀ * exp (-(200*S.metric.dist v z)) + 2 * trialRate N J₀
  byFamily : ∀ q i, (∑ t, family s.item i t * exp (α * S.interaction D N q t)) ≤ (N:ℝ)^111
  byRoot : ∀ q v, (∑ t ∈ pairRows D (v,v), s.item t * exp (α * S.interaction D N q t)) ≤
    (N:ℝ)^111

def tilted (S : Scheme V) (D : Lists I V Ω) (s : State I V Ω) (N : ℕ)
    (β : ℝ) (q t : Item Ω) := s.item t * exp (β * S.interaction D N q t)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem tilted_nn (S : Scheme V) (D : Lists I V Ω) (s : State I V Ω)
    (N : ℕ) (β : ℝ) (q t : Item Ω) : 0 ≤ tilted S D s N β q t :=
  mul_nonneg (s.nonneg _ _) (exp_pos _).le

theorem tiltCap_five (hp : 0 < (N:ℝ)) : (tiltCap N)^5 = (N:ℝ)^((1:ℝ)/20000) := by
  rw [tiltCap,← exp_nat_mul,rpow_def_of_pos hp]
  push_cast
  congr 1
  ring

theorem tiltCap_four (hn : 1 ≤ (N:ℝ)) : (tiltCap N)^4 ≤ N := by
  conv_rhs => rw [← exp_log (zero_lt_one.trans_le hn)]
  rw [tiltCap,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [log_nonneg hn]

theorem few_pins (he : S.CoveredEnds D r) (hg : S.Growth D A)
    (hr : 1 ≤ r) (hn : 2*A*r ≤ tiltCap N) (q : Item Ω) (i : I) :
    (((D.foot q).filter (· ∈ D.ends i)).card:ℝ) ≤ tiltCap N := by
  obtain ⟨y,z,hz⟩ := he i
  have hs : (D.foot q).filter (· ∈ D.ends i) ⊆ S.inside D q y r ∪ S.inside D q z r := by
    intro v hv
    obtain ⟨hv,hw⟩ := mem_filter.mp hv
    exact mem_union.mpr ((hz v hw).imp (fun h => mem_filter.mpr ⟨hv,h⟩)
      (fun h => mem_filter.mpr ⟨hv,h⟩))
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  linarith only [hh,hg.bound q y _ hr,hg.bound q z _ hr,hn]

end Limits

end LinearCycles.ListChoice
end
