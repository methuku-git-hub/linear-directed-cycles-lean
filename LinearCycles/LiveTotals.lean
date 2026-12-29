module

public import LinearCycles.MarkPatterns
public import LinearCycles.LocalEstimates

/-! Only supported slot labels can cause a failure. Every other marked total is zero at every disclosure on the support, irrespective of the stopping rule. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {c₀ : ℝ} {E : Experiment P V ρ δ N} {S : Finset ι}
    {A : Finset (I × V)} {J : ℕ → ι} {x y : ∀ i, Ω i}
namespace Collection
variable (F : Collection E I ν D K c₀ M) {z : ν}
variable [Fintype ν] {F} (h : F.Local S Y)
include h

theorem Local.total (A : Finset (I × V)) (J : ℕ → ι) (j : ℕ) :
    DependsOn P S ((F.tests A).total J j) :=
  fun _ _ hx hy he => sum_congr rfl fun z _ => h.term A J z j _ _ hx hy he

omit [Fintype ν] in
theorem Local.change (hx : (independent P).mass x ≠ 0)
    (hy : (independent P).mass y ≠ 0) (he : Agree S x y)
    (A : Finset (I × V)) (J : ℕ → ι) (j : ℕ) (a : Ω (J j))
    (ha : (P (J j)).mass a ≠ 0) (z : ν) :
    F.change A J j x a z = F.change A J j y a z := by
  rw [Collection.change,Collection.change,h.term A J z j _ _ hx hy he,
    h.term A J z (j+1) _ _ (supported_update P hx ha) (supported_update P hy ha) (agree_update he _ _)]

theorem Local.empty_total (hx : (independent P).mass x ≠ 0)
    (ha : A ∉ shortSets (F.domain ×ˢ Y) F.domain.card) (J : ℕ → ι) (j : ℕ) :
    (F.tests A).total J j x = 0 := by
  apply sum_eq_zero
  intro z _
  refine Eq.trans ?_ (mean_const (reveal P (past J j) x) 0)
  apply Law.congr
  intro u hu
  exact not_ne_iff.mp (mt (h.pattern (z := z) (supported_reveal P hx hu)) ha)

theorem Local.failure_mem (hx : (independent P).mass x ≠ 0)
    (ht : 0 < t) (hf : F.failure A J n U b t x) :
    A ∈ shortSets (F.domain ×ˢ Y) F.domain.card := by
  by_contra ha
  obtain ⟨j,_,_,hj⟩ := hf
  rw [h.empty_total hx ha,h.empty_total hx ha,sub_zero,abs_zero] at hj
  exact ht.not_ge hj

end Collection

end LinearCycles.Guards
end
