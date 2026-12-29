module

public import LinearCycles.SimultaneousRound
public import LinearCycles.OpeningState
public import LinearCycles.ScoreSecond
public import LinearCycles.ScoreExpectation

/-! Fixed data and changing quantities of the selection process. The two extra state variables store the test corrections and the cumulative centered signals. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

open Lists

structure Process (I V : Type) (Ω : I → Type) where
  D : Lists I V Ω
  S : Scheme V
  L : Limits I V
  locations : Places I V
  T : I → V → ℝ
  A : ℝ
  c : ℝ
  M : ℝ
  α : ℝ
  B₁ : ℕ
  d : ℕ
  D₂ : ℕ

namespace Process
open Scheme Limits RoundData DirectedCycles

variable (R : Process I V Ω)
abbrev N := R.L.size
abbrev K := R.L.power
abbrev p := trialRate R.N R.B₁
abbrev scale := R.c * R.S.multiplier
abbrev slope := firstSlope R.D₂ R.α

def remaining (k : ℕ) :=
  R.slope - productFactor R.A * elapsed R.N R.p R.scale k

def invariant [Fintype V] (k : ℕ) (s : State I V Ω) (τ : I → ℝ) (r₀ : (V × V → ℕ → ℝ) × (I → ℝ)) :=
  Account R.L R.S R.D (R.S.board R.N R.p R.c R.M k r₀.1)
    (R.D.premium R.T (R.p^4) (steepness R.N R.d) (priceScale R.N R.K) τ)
    (Signals (signalSlope R.N R.d) r₀.2) r₀.2 (R.remaining k) R.p k s

def data (k : ℕ) (s : State I V Ω) (τ : I → ℝ) (r₀ : (V × V → ℕ → ℝ) × (I → ℝ))
    (ha : R.D.Trial s R.p) : RoundData I V Ω where
  D := R.D
  S := R.S
  L := R.L
  s := s
  B := R.S.board R.N R.p R.c R.M k r₀.1
  T := R.T
  p := R.p
  A := R.A
  θ := theta R.N R.p R.scale k
  d := R.d
  ρ := R.remaining k
  τ := τ
  σ := r₀.2
  trial := ha

structure Sized [Fintype V] (R : Process I V Ω) : Prop where
  alpha : 0 < R.α
  controlled : R.S.Controlled R.N R.p R.c R.M
  normalize : R.S.normalizationFactor R.A (mixedFactor R.A) ≤ R.M
  slope : productFactor R.A ≤ R.slope * R.M
  loss : R.S.LossScale R.N R.K R.B₁ R.d
  slow : 2100 ≤ R.B₁
  room : 1000*(R.K+R.B₁) ≤ R.d
  price : R.L.fee = trialRate R.N (R.d/4)
  area : EndArea R.A R.N
  endScale : EndScale R.N R.d
  signal : SignalScale R.N R.d
  budget : BudgetScale R.N
  square : squareFactor R.A ≤ (R.N:ℝ)
  high : R.S.height = topIndex R.N
  geo : R.S.Geometry R.D R.A
  length : ∀ q, ((R.D.foot q).card:ℝ) ≤ R.A*R.N
  few : R.S.FewEnds R.D R.N
  pins : R.D.Pins R.T R.N
  strong : ∀ i v, R.D.strong i v → R.L.cap i v ≤ trialRate R.N (R.d/2+R.K)
  weak : ∀ i v, ¬ R.D.strong i v → trialRate R.N R.d ≤ R.T i v
  ends : ∀ i v, v ∈ R.D.ends i → R.L.cap i v ≤ R.T i v
  bulk : ∀ i v, v ∉ R.D.ends i → R.L.cap i v ≤ trialRate R.N (2*R.d)
  placed : R.locations.Located R.D R.N
  close : ∀ v z, R.S.metric.dist v z ≤ 4*(R.S.height:ℝ) →
    ReachWithin (undirected R.locations.graph) R.locations.radius v z

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem next (k : ℕ) : R.remaining (k+1) =
    R.remaining k - productFactor R.A * theta R.N R.p R.scale k := by
  rw [remaining,remaining,elapsed_step]
  ring

end Process

end LinearCycles.ListChoice
end
