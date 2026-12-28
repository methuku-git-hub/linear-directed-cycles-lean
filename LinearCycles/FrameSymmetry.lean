module

public import LinearCycles.FirstLetter
public import LinearCycles.Marginals

/-! Invariance of the recursive restrictions under a change of frame fixing
the starting vertex. This includes the nonlinear endpoint tests. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {X : Digraph V} {e : V} {s : Equiv.Perm A} {g : Equiv.Perm V}

structure Preserves (D : Model A V) (g : Equiv.Perm V) (s : Equiv.Perm A) : Prop where
  raw : ∀ a, D.law.mass (s a) = D.law.mass a
  early : ∀ x, D.early (turn s x) = D.early x
  last : ∀ x, D.last (turn s x) = g (D.last x)
  tax : ∀ x, D.tax (turn s x) = D.tax x

variable {D} (h : Preserves D g s)
include h
omit [Fintype V] in
theorem Preserves.test (x : List A) : D.test (turn s x) = D.test x := by
  suffices hh : ∀ n, ∀ x : List A, x.length = n → D.test (turn s x) = D.test x from hh _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    have he (y : List A) (hy : y.length = n) : D.pre D.test (turn s y) = D.pre D.test y := by
      rw [pre,pre,h.early,turn_strict s (fun z hz => ih z.length (hz.trans_eq hy) z rfl)]
    have hu (v) : D.observed D.test n (g v) = D.observed D.test n v := by
      unfold observed
      congr 1
      rw [← turn_avg s D.law h.raw n (fun y => if D.last y = g v then D.pre D.test y else 0)]
      apply avg_congr
      intro y hy
      rw [h.last,he _ hy,g.injective.eq_iff]
    rw [D.test_eq (turn s x),D.test_eq x,h.early,h.last,h.tax,turn_length,hx,hu]

def entry (D : Model A V) (n : ℕ) (v : V) := avg D.law n (atEnd D.last (weight D.test) v)

omit [Fintype V] in
theorem Preserves.entry (n : ℕ) (v : V) : D.entry n (g v) = D.entry n v := by
  rw [Model.entry,Model.entry,← turn_avg s D.law h.raw]
  apply avg_congr
  intro x _
  rw [atEnd,atEnd,h.last,turn_weight s h.test,g.injective.eq_iff]

omit h
omit [Fintype V] in
theorem entry_nonneg (D : Model A V) (n : ℕ) (v : V) : 0 ≤ D.entry n v := by
  refine avg_nonneg _ fun x _ => ?_
  rw [atEnd]; split
  · exact (weight_mem D.test_unit _).1
  exact le_rfl

theorem entry_sum (D : Model A V) (n : ℕ) : ∑ v, D.entry n v = D.sigma n := by
  unfold entry
  rw [← avg_sum]
  exact avg_congr _ fun x _ => by simp [atEnd]

structure Framed (D : Model A V) (X : Digraph V) (e : V) : Prop where
  move : ∀ x : List A, ∃ g : automorphismGroup X, g • e = D.last x ∧
    ∀ y : List A, D.last (x++y) = g • D.last y
  fixed : ∀ g : automorphismGroup X, g • e = e → ∃ s, Preserves D g.val s

end LinearCycles.Intervals.Model
end
