module

public import LinearCycles.StrongPowers

/-! Stopped estimates for a sum over sampled configurations. The failure event is local to the collection. Success is interpreted using the numerical bounds at the preceding step. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {J : ℕ → ι} {x : ∀ i, Ω i} {c₀ : ℝ} {A : Finset (I × V)}
variable {E : Experiment P V ρ δ N} {Z : Type} {z : ν} {F₀ D₂ J₀ r : ℕ}
variable {d : ℕ}
namespace Collection.Groups
variable {F : Collection E I ν D K c₀ (markFactor N F₀)} [Fintype ν] [Fintype Z]
    (G : Groups F Z)

def validForecast (J : ℕ → ι) (n : ℕ) (x : ∀ i, Ω i) :=
  ∀ j < n, ∀ a, G.forecast (J j) (past J (j+1)) (Function.update x (J j) a) ≤ (N:ℝ)^110

def controlled (J : ℕ → ι) (n d : ℕ) (x : ∀ i, Ω i) :=
  ∀ j < n, ∀ A, ∀ k ∈ G.usingAt (J j), G.subtotal J j x A k ≤ strongCost N d

def readyAt (F : Collection E I ν D K c₀ (markFactor N F₀)) (J : ℕ → ι) (J₀ : ℕ) :=
  ∀ A x, (F.tests A).total J 0 x + cutoff N (10*J₀) ≤ (N:ℝ)^110

def badTurn (F : Collection E I ν D K c₀ (markFactor N F₀))
    (J : ℕ → ι) (n d J₀ : ℕ) (A : Finset (I × V)) :=
  F.failure A J n ((N:ℝ)^110) (turnCost N d) (cutoff N (10*J₀))

variable (he : Exponents J₀ d D₂ F₀) (hj : Set.InjOn J ↑(range n)) (h₀ : readyAt F J J₀)
include he hj h₀

include G in
omit [Fintype Z] in
theorem turn_risk (hn : 200 ≤ N) (hr : ρ ≤ 1) (hd : F.domain.card ≤ N^2)
    (A : Finset (I × V)) :
    (independent P).prob (badTurn F J n d J₀ A) ≤ exp (-((N:ℝ)^20)) := by
  refine F.risk hj hn hr hd G.six (fun x => ?_) he.limits.2.2.2.1 he.limits.2.2.2.2
    (he.small_jump hn)
  exact le_trans (le_add_of_nonneg_right (by unfold cutoff; positivity)) (h₀ A x)

omit he in
theorem turn_stable (hd : δ ≤ 1/10) (hf : G.validForecast J n x) (hc : G.controlled J n d x)
    (hx : ∀ A, ¬badTurn F J n d J₀ A x) (hk : j ≤ n) :
    F.stable J j x (cutoff N (10*J₀)) := by
  refine F.all_steps (U := (N:ℝ)^110) (b := turnCost N d) (by unfold cutoff; positivity)
    (fun A => h₀ A x) (fun k ht _ A a _ => ?_) hx j hk
  exact G.group_jump hd (fresh J hj k ht) (by unfold strongCost cutoff; positivity)
    (hc k ht A) (hf k ht) a

omit he in
theorem turn_upper (hd : δ ≤ 1/10) (hf : G.validForecast J n x) (hc : G.controlled J n d x)
    (hx : ∀ A, ¬badTurn F J n d J₀ A x) (hn : past J n = univ) (A : Finset (I × V)) :
    markFactor N F₀^A.card * ∑ z, (F.weights z).adjusted E univ x A * F.observable z x ≤
      (F.tests A).total J 0 x + cutoff N (10*J₀) := by
  have hh := (le_abs_self _).trans (G.turn_stable hj h₀ hd hf hc hx le_rfl A)
  have hu := sub_le_iff_le_add'.mp hh
  rw [Finset.mul_sum]
  simpa only [Tests.total,F.actual hn,mul_assoc] using hu

end Collection.Groups

end LinearCycles.Guards
end
