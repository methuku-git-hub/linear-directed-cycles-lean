module

public import LinearCycles.RecordEvents
public import LinearCycles.DegreeForecast

/-! The sum of configuration weights for a turn is at most the number of families divided by the scale. If either choice is absent the sum vanishes. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
open Guards
variable {R : A → Type} [∀ z, Fintype (R z)] {d : ℝ}
variable (hd : 0 < d) (Z : Finset V) (W : Kernel V) (T : Triple V) (R : A → Type) [∀ z, Fintype (R z)]

def count (x : Draw X A) (q : Turn V) :=
  ∑ l : Sigma R, (events P a Z W T R hd).value (q,l) x

theorem count_eq (x : Draw X A) (q : Turn V) :
    count P a hd Z W T R x q = Paths.extend (fun z => (Fintype.card (R z):ℝ))
      (record Z W T q x) * d⁻¹ := by
  simpa [count] using over_rows P a hd Z W T (fun z (_ : R z) => 1) q x

theorem count_nonneg (x : Draw X A) (q : Turn V) : 0 ≤ count P a hd Z W T R x q :=
  sum_nonneg fun _ _ => (events P a Z W T R hd).nonneg _ _

theorem count_off (x : Draw X A) (q : Turn V) (hn : ¬Legal Z W q) :
    count P a hd Z W T R x q = 0 := by simp [count_eq,record,hn,Paths.extend]

theorem count_cap (hc : ∀ z, Fintype.card (R z) ≤ 18) (x : Draw X A) (q : Turn V) :
    count P a hd Z W T R x q ≤ 18*d⁻¹ := by
  rw [count_eq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  cases record Z W T q x with
  | none => norm_num [Paths.extend]
  | some z => simp only [Paths.extend]; exact_mod_cast hc z

def opposite (b : Arc V) (q : Turn V) : Arc V := if q.1 = b then q.2 else q.1

theorem count_partner (hc : ∀ z, Fintype.card (R z) ≤ 18) (x : Draw X A) (b : Arc V) (q : Turn V) :
    count P a hd Z W T R x q ≤ 18*d⁻¹ * taken x (opposite b q) := by
  unfold taken
  split
  · rw [mul_one]
    exact count_cap P a hd Z W T R hc x q
  next h =>
    have hn : record Z W T q x = none := by
      unfold record pick
      split <;> [skip; rfl]
      split <;> [skip; rfl]
      next h₁ =>
        split <;> [skip; rfl]
        next h₂ => exact (h (by unfold opposite; split <;> assumption)).elim
    simp [count_eq,hn,Paths.extend]

theorem incident_bound (hc : ∀ z, Fintype.card (R z) ≤ 18) (x : Draw X A) (b : Arc V) :
    inc b (count P a hd Z W T R x) ≤
      18*d⁻¹*((∑ k ∈ Z, taken x (b.2,k)) + ∑ k ∈ Z, taken x (k,b.1)) := by
  refine (inc_cost b (count_nonneg P a hd Z W T R x)
    (fun q => mul_nonneg (by positivity : 0 ≤ 18*d⁻¹) (taken_limits x (opposite b q)).1)
    (count_partner P a hd Z W T R hc x b) (count_off P a hd Z W T R x)).trans_eq ?_
  have ho (i : V) : opposite b ((i,b.1),b) = (i,b.1) := by
    simp [opposite]
    exact fun h => h.symm
  simp only [ho,mul_add,Finset.mul_sum]
  simp [opposite]

end LinearCycles.Sampling
end
