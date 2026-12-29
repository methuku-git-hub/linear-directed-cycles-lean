module

public import LinearCycles.SiteTests

/-! Omissions on one row are nested when a more distant test has the same root. Its own corrections are new omissions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}

def steps (S : Scheme V) (a : V × V) := S.levels.filter fun h => S.radius a < h

def omitAt (S : Scheme V) (a b : V × V) (h : ℕ) :=
  if b.1 = a.1 then S.gap b ≤ S.radius a
  else S.metric.dist a.1 b.1 ≤ max (S.radius a:ℝ) (S.width*(h:ℝ))

def omittedSet (S : Scheme V) (a b : V × V) :=
  (S.steps b).filter (S.omitAt a b)

def contribution (Z : V × V → ℕ → ℝ) (a : V × V) (h : ℕ) :=
  Feedback.energy ((h:ℝ)^2) (Z a h)

def energy (S : Scheme V) (Z : V × V → ℕ → ℝ) (a : V × V) :=
  ∑ h ∈ S.steps a, contribution Z a h

def omitted (S : Scheme V) (D : Lists I V Ω) (Z : V × V → ℕ → ℝ)
    (a : V × V) (q : Item Ω) :=
  ∑ b ∈ S.tests D q, ∑ h ∈ S.omittedSet a b, contribution Z b h

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem level_pos (hh : h ∈ S.levels) : 2 ≤ h := by
  have := S.above h hh
  have := S.large
  omega

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem contribution_nn (Z : V × V → ℕ → ℝ) (hh : h ∈ S.steps a) :
    0 ≤ contribution Z a h := by
  have hn : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by
    have := level_pos (mem_filter.mp hh).1
    omega)
  rw [contribution,Feedback.piecewise (by positivity)]
  split
  · exact le_rfl
  split
  · positivity
  next h' =>
    linarith only [lt_of_not_ge h',show 0 ≤ ((h:ℝ)^2)⁻¹ by positivity]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem omitted_nn (S : Scheme V) (D : Lists I V Ω) (Z : V × V → ℕ → ℝ)
    (a : V × V) (q : Item Ω) : 0 ≤ S.omitted D Z a q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ hh => contribution_nn Z (mem_filter.mp hh).1

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem self_set (ha : S.valid a) : S.omittedSet a a = S.steps a := by
  refine filter_true_of_mem fun h _ => ?_
  have := (radius_bounds ha).2
  have hn : 0 ≤ S.gap a := S.metric.nn _ _
  rw [omitAt,ite_eq_left rfl]
  linarith

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem distant_set (he : a.1 = b.1) (hg : (S.radius a:ℝ) < S.gap b) :
    S.omittedSet a b = ∅ := by
  ext h
  simp [omittedSet,omitAt,he,hg.not_ge]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem nested (he : a.1 = b.1) (hr : S.radius a ≤ S.radius b) (e : V × V) :
    S.omittedSet a e ⊆ S.omittedSet b e := by
  intro h hh
  obtain ⟨hh,hu⟩ := mem_filter.mp hh
  refine mem_filter.mpr ⟨hh,?_⟩
  rw [omitAt,he] at hu
  rw [omitAt]
  split <;> rename_i h'
  · rw [ite_eq_left h'] at hu
    exact hu.trans (Nat.cast_le.mpr hr)
  rw [ite_eq_right h'] at hu
  exact hu.trans (max_le_max (Nat.cast_le.mpr hr) le_rfl)

end Scheme

end LinearCycles.ListChoice
end
