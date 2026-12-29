module

public import LinearCycles.HitNumerator

/-! The two rules differ only in the sites tested for hits and the indices included in the capped exponential. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

abbrev Proposals {I : Type} (Ω : I → Type) := ∀ i, Option (Ω i)
abbrev Key (V : Type) := Σ _ : V × V, ℕ

structure Retained (V : Type) where
  sites : Finset V
  keys : Finset (Key V)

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

def full (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) : Retained V :=
  ⟨D.foot q,(S.tests D q).sigma S.steps⟩

def keep (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) : Retained V :=
  ⟨(D.foot q).filter fun v => (S.radius a:ℝ) < S.metric.dist a.1 v,
    (S.full D q).keys.filter fun j => ¬ S.omitAt a j.1 j.2⟩

def shift (Z Z' : V × V → ℕ → ℝ) (β : Key V) :=
  contribution Z β.1 β.2 - contribution Z' β.1 β.2

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem key_full : β ∈ (S.full D q).keys ↔ S.member D β.1 q ∧ β.2 ∈ S.steps β.1 := by
  simp only [full,mem_sigma,mem_tests]

theorem key_keep : β ∈ (S.keep D a q).keys ↔
    (S.member D β.1 q ∧ β.2 ∈ S.steps β.1) ∧ ¬ S.omitAt a β.1 β.2 := by
  simp only [keep,mem_filter,key_full]

theorem removed_keys (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :
    (S.full D q).keys \ (S.keep D a q).keys = (S.tests D q).sigma (S.omittedSet a) := by
  ext β
  simp only [mem_sdiff,key_full,key_keep,mem_sigma,mem_tests,omittedSet,mem_filter]
  tauto

theorem removed_sites (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :
    (S.full D q).sites \ (S.keep D a q).sites =
      (D.foot q).filter fun v => S.metric.dist a.1 v ≤ S.radius a := by
  ext v
  simp only [mem_sdiff,full,keep,mem_filter,← not_lt]
  tauto

theorem cancellation (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω)
    (Z Z' : V × V → ℕ → ℝ) :
    (∑ β ∈ (S.full D q).keys \ (S.keep D a q).keys, shift Z Z' β) =
      S.omitted D Z a q - S.omitted D Z' a q := by
  rw [removed_keys,Finset.sum_sigma]
  simp only [shift,omitted,sum_sub_distrib]

theorem keep_sites : (S.keep D a q).sites ⊆ (S.full D q).sites := filter_subset _ _
theorem keep_keys : (S.keep D a q).keys ⊆ (S.full D q).keys := filter_subset _ _

end Scheme

end LinearCycles.ListChoice
end
