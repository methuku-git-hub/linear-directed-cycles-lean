module

public import LinearCycles.ReducedCost

/-! The two column copies for a family cut. Local columns price shared sites in that family. Global columns price shared strong roots and distant pairs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

structure Limits (I V : Type) where
  size : ℕ
  power : ℕ
  fee : ℝ
  cap : I → V → ℝ
  large : 1 ≤ (size:ℝ)
  nonneg : 0 ≤ fee
  positive : ∀ i v, 0 < cap i v

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}

def family (W : Item Ω → ℝ) (i : I) (q : Item Ω) := if q.1 = i then W q else 0

def localRate (L : Limits I V) (D : Lists I V Ω) (i : I) (q t : Item Ω) :=
  ∑ v ∈ D.foot q, if v ∈ D.foot t then 2 / L.cap i v else 0

def distantRate (S : Scheme V) (D : Lists I V Ω) (v : V) (q t : Item Ω) :=
  ∑ z ∈ D.foot q, if S.horizon < S.metric.dist v z ∧ rooted D (v,z) t then
    exp (100*S.horizon) else 0

def strongRate (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (v : V) (q t : Item Ω) :=
  if D.strong q.1 v then
    (if rooted D (v,v) t then trialRate L.size (2*L.power) else 0) + distantRate S D v q t
  else 0

def globalRate (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (q t : Item Ω) :=
  ∑ v ∈ D.foot q, L.strongRate S D v q t

def origin : Item Ω ⊕ Item Ω → Item Ω := Sum.elim id id

def weight (Γ : I → ℝ) (W : Item Ω → ℝ) (i : I) : Item Ω ⊕ Item Ω → ℝ :=
  Sum.elim (family W i) (fun t => Γ t.1 * W t)

def coefficient (L : Limits I V) (S : Scheme V) (D : Lists I V Ω)
    (i : I) (q : Item Ω) : Item Ω ⊕ Item Ω → ℝ :=
  Sum.elim (L.localRate D i q) (L.globalRate S D q)

def charges (L : Limits I V) (S : Scheme V) (D : Lists I V Ω)
    (Γ : I → ℝ) (ρ₀ : ℝ) (P W : Item Ω → ℝ) (i : I) :
    Charges (Item Ω) (Item Ω ⊕ Item Ω) where
  row := family W i
  price := P
  col := weight Γ W i
  fee := Sum.elim (fun _ => 1) (fun _ => L.fee)
  rate := fun q c => L.coefficient S D i q c * exp (ρ₀ * S.interaction D L.size q (origin c))

def forbids (D : Lists I V Ω) (q : Item Ω) (j : I) :=
  ∃ v ∈ D.foot q, D.weakHit j q.1 v

def signalPrice (D : Lists I V Ω) (Y : I → ℝ) (q : Item Ω) :=
  ∑ j, if forbids D q j then Y j else 0

def prices (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (Y : I → ℝ) (W : Item Ω → ℝ) (q : Item Ω) :=
  S.price D B W L.size q + signalPrice D Y q

def total (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (Γ Y : I → ℝ) (ρ₀ : ℝ) (W : Item Ω → ℝ) (i : I) :=
  (L.charges S D Γ ρ₀ (L.prices S D B Y W) W i).net.total

end Limits

end LinearCycles.ListChoice
end
