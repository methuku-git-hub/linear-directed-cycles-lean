module

public import LinearCycles.JointJump

/-! Transport for a marked collection, stopped only by its immediate numerical bounds. The first step at which a bound fails is itself covered. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {A B : Finset (I × V)} {a c : I} {v : V} {m : I × V} {z : ν}
variable {J : ℕ → ι} {x : ∀ i, Ω i}
variable {c₀ : ℝ} {Q : Slots I V} {E : Experiment P V ρ δ N}
variable {S : Finset ι} {r : Finset ν} {w : ℝ}
namespace Collection
variable [Fintype ν] (F : Collection E I ν D K c₀ M)
variable {η : ℝ}

def failure (A : Finset (I × V)) (J : ℕ → ι) (n : ℕ) (U b t : ℝ) (x : ∀ i, Ω i) :=
  ∃ j < n, F.allowed A J U b j x ∧
    t ≤ |(F.tests A).total J (j+1) x - (F.tests A).total J 0 x|

theorem transport (hj : Set.InjOn J ↑(range n))
    (hi : ∀ x, (F.tests A).total J 0 x ≤ U)
    (hl : ∀ z, ((F.coords z).card:ℝ) + F.domain.card * ρ ≤ L)
    (hjmp : b + 3 * F.hitPrice U ≤ η)
    (hL : 1 ≤ L) (hb : 0 < η) (ht : 0 < t) (hu : t ≤ U) :
    (independent P).prob (F.failure A J n U b t) ≤ 2 * exp (-(t^2 / (96*L*U*η))) := by
  refine (F.tests A).reservations J (F.allowed A J U b) hj
    (fun j _ _ h k hk => h k (by omega)) (fun _ _ _ _ h => F.allowed_past h A U b)
    hi (fun z => (add_le_add le_rfl (F.cost A z _)).trans (hl z)) ?_ hL hb ht hu
  intro j h x ha a hm
  exact (F.jump ha (ht.le.trans hu) (fresh J hj j h) a hm).trans hjmp

theorem no_support (h : ∀ z, F.coords z = ∅) (A : Finset (I × V)) (J : ℕ → ι)
    (j : ℕ) (x : ∀ i, Ω i) (a : Ω (J j)) :
    ∑ z ∈ F.affected (J j), F.change A J j x a z ≤ 0 := by
  simp [affected,h]

end Collection

end LinearCycles.Guards
end
