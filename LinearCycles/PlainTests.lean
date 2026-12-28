module

public import LinearCycles.GuardWindows
public import LinearCycles.GuardEndpoints

/-! For observables identically one, the test is exactly the scaled sum of the current list weights. Its stopped failure probability requires no additional jump hypothesis. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {E : Experiment P V ρ δ N} {A : Finset (I × V)} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Collection E I ν D K c₀ (markFactor N F₀)}

namespace Collection
variable [Fintype ν] (F : Collection E I ν D K c₀ (markFactor N F₀))

def sumAt (A : Finset (I × V)) (S : Finset ι) (x : ∀ i, Ω i) :=
  markFactor N F₀^A.card * ∑ z, (F.weights z).adjusted E S x A

def initial (A : Finset (I × V)) :=
  markFactor N F₀^A.card * ∑ z, (F.weights z).value A

def bad (J : ℕ → ι) (n D₂ : ℕ) (A : Finset (I × V)) :=
  F.failure A J n ((N:ℝ)^110) 0 (cutoff N (3*D₂))

variable (hf : ∀ z y, F.observable z y = 1)
include hf

theorem total_plain (A : Finset (I × V)) (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) :
    (F.tests A).total J j x = F.sumAt A (past J j) x := by
  rw [Tests.total,sumAt,Finset.mul_sum]
  exact sum_congr rfl fun z _ => F.certain (hf z) A J j x

theorem initial_plain (A : Finset (I × V)) (J : ℕ → ι) (x : ∀ i, Ω i) :
    (F.tests A).total J 0 x = F.initial A := by
  rw [F.total_plain hf]
  simp only [sumAt,initial,Prices.adjusted,weight,past,range_zero,image_empty,prod_empty,mul_one]

variable (hc : ∀ z, F.coords z = ∅)
include hc

theorem plain_risk (hj : Set.InjOn J ↑(range n))
    (hn : 200 ≤ N) (hr : ρ ≤ 1) (hd : F.domain.card ≤ N^2)
    (hk : 2*(3*D₂)+241 ≤ F₀) (hi : F.initial A ≤ (N:ℝ)^110) :
    (independent P).prob (F.bad J n D₂ A) ≤ exp (-((N:ℝ)^20)) := by
  exact F.risk hj hn hr hd (fun z => by rw [hc z]; simp)
    (fun x => (F.initial_plain hf A J x).trans_le hi) hk le_rfl (by unfold cutoff; positivity)

theorem plain_success (hi : ∀ A, F.initial A + cutoff N (3*D₂) ≤ (N:ℝ)^110)
    (h : ∀ A, ¬ F.bad J n D₂ A x) (hj : j ≤ n) (A : Finset (I × V)) :
    |F.sumAt A (past J j) x - F.initial A| ≤ cutoff N (3*D₂) := by
  have hh := F.individual (U := (N:ℝ)^110) (J := J) (x := x) (n := n) (t := cutoff N (3*D₂))
    (by unfold cutoff; positivity) (fun B => by rw [F.initial_plain hf]; exact hi B)
    hc h j hj A
  rwa [F.total_plain hf A J j,F.initial_plain hf] at hh

end Collection

end LinearCycles.Guards
end
