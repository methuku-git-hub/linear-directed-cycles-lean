module

public import LinearCycles.MarkJump

/-! Separate a single disclosure into terms whose observables use the coordinate and those controlled by adding a mark. Numerical stopping bounds depend only on the past. -/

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

def affected (i : ι) := univ.filter fun z => i ∈ F.coords z

def change (A : Finset (I × V)) (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) (a : Ω (J j)) (z : ν) :=
  |(F.tests A).term J z (j+1) (Function.update x (J j) a) - (F.tests A).term J z j x|

def allowed (A : Finset (I × V)) (J : ℕ → ι) (U b : ℝ) (j : ℕ) (x : ∀ i, Ω i) :=
  ∀ k ≤ j, F.capped A J k x U ∧ ∀ a, (P (J k)).mass a ≠ 0 → ∑ z ∈ F.affected (J k), F.change A J k x a z ≤ b

theorem jump (h : F.allowed A J U b j x) (hu : 0 ≤ U)
    (hj : J j ∉ past J j) (a : Ω (J j)) (ha : (P (J j)).mass a ≠ 0) :
    ∑ z, F.change A J j x a z ≤ b + 3 * F.hitPrice U := by
  have hs : ∀ z ∈ univ \ F.affected (J j), J j ∉ F.coords z := by
    intro z hz he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
  obtain ⟨hh,hi⟩ := h j le_rfl
  rw [← sum_sdiff (subset_univ (F.affected (J j))),add_comm]
  exact add_le_add (hi a ha) (F.outside hh hu hs hj a)

theorem total_eq {x y : ∀ i, Ω i} (h : Agree (past J j) x y) (A : Finset (I × V)) :
    (F.tests A).total J j x = (F.tests A).total J j y :=
  sum_congr rfl fun z _ => (F.tests A).dep J z j x y h

omit [Fintype ν] in
theorem change_eq {x y : ∀ i, Ω i} (h : Agree (past J j) x y) (A : Finset (I × V))
    (a : Ω (J j)) (z : ν) : F.change A J j x a z = F.change A J j y a z := by
  have he : Agree (past J (j+1)) (Function.update x (J j) a) (Function.update y (J j) a) := by
    rw [past_succ]
    intro i hi
    by_cases hh : i = J j
    · subst i; simp
    rw [Function.update_of_ne hh,Function.update_of_ne hh]
    exact h i ((mem_insert.mp hi).resolve_left hh)
  rw [change,change,(F.tests A).dep J z j x y h,(F.tests A).dep J z (j+1) _ _ he]

theorem allowed_past {x y : ∀ i, Ω i} (h : Agree (past J j) x y) (A : Finset (I × V)) (U b : ℝ) :
    F.allowed A J U b j x ↔ F.allowed A J U b j y := by
  have he (k) (hk : k ≤ j) : Agree (past J k) x y := fun i hi => h i (past_mono J hk hi)
  unfold allowed capped
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  simp only [F.total_eq (he k hk),F.change_eq (he k hk)]

end Collection

end LinearCycles.Guards
end
