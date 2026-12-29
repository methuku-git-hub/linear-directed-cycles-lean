module

public import LinearCycles.OpeningState
public import LinearCycles.DiscountMean
public import LinearCycles.RoundEstimates
public import LinearCycles.EndEstimates

/-! A single trial with its current history and two kinds of column. All random variables are defined before the choice of an accepted matching. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

open Lists Scheme Limits

structure RoundData (I V : Type) (Ω : I → Type) [∀ i, Fintype (Ω i)] where
  D : Lists I V Ω
  S : Scheme V
  L : Limits I V
  s : State I V Ω
  B : Board V
  T : I → V → ℝ
  p : ℝ
  A : ℝ
  θ : ℝ
  d : ℕ
  ρ : ℝ
  τ : I → ℝ
  σ : I → ℝ
  trial : D.Trial s p

namespace RoundData
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable (F)

abbrev N := F.L.size
abbrev K := F.L.power
abbrev P := independent F.trial.law

def Γ := F.D.premium F.T (F.p^4) (steepness F.N F.d) (priceScale F.N F.K) F.τ
def Y := Signals (signalSlope F.N F.d) F.σ
def nextEnd (x : Proposals Ω) := F.D.update F.s F.T (F.p^4) F.τ F.N x
def nextPremium (x : Proposals Ω) :=
  F.D.premium F.T (F.p^4) (steepness F.N F.d) (priceScale F.N F.K) (F.nextEnd x)
def boost (c : Item Ω ⊕ Item Ω) (x : Proposals Ω) : ℝ :=
  c.elim (fun _ => 1) (fun t => F.nextPremium x t.1 / F.Γ t.1)

def dropRate := productFactor F.A * F.θ
def discount (q : Item Ω) (c : Item Ω ⊕ Item Ω) :=
  exp (-(F.dropRate * F.S.interaction F.D F.N q (Limits.origin c)))

def old (i : I) := F.L.charges F.S F.D F.Γ F.ρ (F.L.prices F.S F.D F.B F.Y F.s.item) F.s.item i

def change (b : Bool) (q : Item Ω) (R : Retained V) :=
  if b then F.S.factorAt F.D F.B F.s.item F.P F.T F.N q R
  else R.hardRate F.D q F.P (F.S.corrections F.D F.B F.s.item F.P)

def row (b : Bool) (q : Item Ω) := F.change b q (F.S.full F.D q)
def col (b : Bool) (c : Item Ω ⊕ Item Ω) (x : Proposals Ω) :=
  c.elim (fun t => F.row b t x) (fun t => F.row true t x) * F.boost c x

def X (a : V × V) := F.S.errorAt F.D F.B F.s F.P F.T F.N F.p a

def clipped (q : Item Ω) (x : Proposals Ω) :=
  min 1 (∑ a ∈ F.S.tests F.D q, (max (F.S.score F.D F.B F.s.item a + F.X a x) 0)^2)

def direct (b : Bool) (q : Item Ω) (x : Proposals Ω) :=
  (∑ a ∈ F.S.tests F.D q, F.S.factor F.D F.B a q * F.change b q (F.S.keep F.D a q) x) /
    (F.N:ℝ)^30 + F.row b q x * (F.clipped q x + signalPrice F.D F.Y q)

def moved (i : I) (b : Bool) (x : Proposals Ω) :=
  (F.old i).moved (F.row b) (F.col b) F.discount (F.direct b) x

def maximum (i : I) (x : Proposals Ω) :=
  min (F.D.exposure F.T i x) (2 * Lists.allowance F.N)

def fees (i : I) (x : Proposals Ω) :=
  3 * Lists.allowance F.N * F.D.mixing F.T F.N i x +
    (F.N:ℝ)^(-(2:ℝ)/1000) * F.maximum i x

def value (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)) (b : Bool) (x : Proposals Ω) :=
  ((F.moved i b x).mass - 1)^2 / 2 + (F.moved i b x).cost κ

def estimate (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)) (x : Proposals Ω) :=
  F.value i κ true x + F.fees i x

def difference (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)) (x : Proposals Ω) :=
  F.estimate i κ x - F.value i κ false x

end RoundData

end LinearCycles.ListChoice
end
