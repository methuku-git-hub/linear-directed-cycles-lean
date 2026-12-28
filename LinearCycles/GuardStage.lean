module

public import LinearCycles.FamilyTests

/-! A stage consists of an experiment with a complete disclosure order. The initial bounds are numerical assertions about scaled sums, independent of the experiment. -/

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
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}

def scaled (F₀ : ℕ) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (A : Finset (Place p × V)) :=
  markFactor N F₀^A.card * ∑ o, (W o).value A

structure Stage (E : Experiment P V ρ δ N) (p : Plan) (J : ℕ → ι) (n F₀ D₂ : ℕ) : Prop where
  full : past J n = univ
  injective : Set.InjOn J ↑(range n)
  scale : WindowScale p.radius N
  site : ρ ≤ siteLimit N
  size : 2*(3*D₂)+241 ≤ F₀

structure Ready (F₀ : ℕ) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀) : Prop where
  count : F.slots.card ≤ N^2
  charge : c₀ ≤ exp (1/4)
  active : ∀ o, Y₀ o ⊆ F.deep
  value : ∀ A, scaled F₀ W A ≤ 13

namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Ready F₀ W)
include s

theorem one : 1 ≤ (N:ℝ) := by exact_mod_cast (by have := s.scale.large; omega : 1 ≤ N)

theorem slack : 13 + cutoff N (3*D₂) ≤ (N:ℝ)^110 := by
  have hn : (200:ℝ) ≤ N := by exact_mod_cast s.scale.large
  have hu : cutoff N (3*D₂) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.one)
  exact (by linarith : 13 + cutoff N (3*D₂) ≤ N).trans (le_self_pow₀ s.one (by decide))

def bad (s : Stage E p J n F₀ D₂) (h : Ready F₀ W) (A : Finset (Place p × V)) :=
  (familyTests E s.scale s.site h.charge F₀ h.active W).bad J n D₂ A

def passed (s : Stage E p J n F₀ D₂) (h : Ready F₀ W) (x : ∀ i, Ω i) :=
  ∀ A, ¬s.bad h A x

def current (E : Experiment P V ρ δ N) (J : ℕ → ι) (j F₀ : ℕ)
    (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀) (x : ∀ i, Ω i) (A : Finset (Place p × V)) :=
  markFactor N F₀^A.card * ∑ o, (W o).adjusted E (past J j) x A

include h
theorem margin (A : Finset (Place p × V)) :
    scaled F₀ W A + cutoff N (3*D₂) ≤ (N:ℝ)^110 :=
  (add_le_add (h.value A) le_rfl).trans s.slack

theorem risk (A : Finset (Place p × V)) :
    (independent P).prob (s.bad h A) ≤ exp (-((N:ℝ)^20)) := by
  refine family_risk E s.scale s.site h.charge F₀ h.active W s.injective h.count s.size ?_
  exact le_trans (le_add_of_nonneg_right (by unfold cutoff; positivity)) (s.margin h A)

theorem deviation (hx : s.passed h x) (hj : j ≤ n) (A : Finset (Place p × V)) :
    |current E J j F₀ W x A - scaled F₀ W A| ≤ cutoff N (3*D₂) :=
  family_success E s.scale s.site h.charge F₀ h.active W (s.margin h) hx hj A

end Stage

end LinearCycles.Guards
end
