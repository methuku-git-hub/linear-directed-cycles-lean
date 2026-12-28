module

public import LinearCycles.PriorCap

/-! Truncate the information allowance below a fixed threshold. Induction
proves that these lengths cannot stop, independently of the later estimates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {X : Digraph V} {e : V} {ε ρ : ℝ} {N u : ℕ} {r s : ℕ → ℝ}

def late (u : ℕ) (s : ℕ → ℝ) (n : ℕ) := if n ≤ u then 0 else s n

structure Ready (D : Model A V) (X : Digraph V) (e : V) (ε ρ : ℝ) (N u : ℕ)
    (r s : ℕ → ℝ) : Prop where
  budget : D.Budget ε r (late u s) N
  action : D.Framed X e
  cap : D.RawCap ρ
  nonneg : 0 ≤ ρ
  tax : ∀ x, 0 ≤ D.tax x
  short : ∀ l, 0 < l → l ≤ u → 2*ρ ≤ exp (-(D.score l+1))
  threshold : 1 ≤ u
  chance : ∀ i, 0 < s (i+1) ∧ s (i+1) ≤ 1

variable {D} (h : D.Ready X e ε ρ N u r s)
include h

omit [Fintype V] in
theorem Ready.one : ∀ x, x.length = 1 → D.test x = 1 :=
  test_one h.budget.single h.cap h.tax (by linarith [h.short 1 (by decide) h.threshold,h.nonneg])

theorem Ready.initial (hk : k ≤ u) (hk' : k ≤ N) : D.Stage ε r (late u s) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp (l) (hl : l < k) := ih l hl (hl.le.trans hk) (hl.le.trans hk')
    apply h.budget.next_stage hk' hp
    intro he hq
    have ht := (h.budget.provisional_step he hk' hp).2
    have hz := zero_debit h.action h.cap h.nonneg h.budget.single h.one h.tax
      he hq h.budget.small ht (h.short k he hk)
    rw [hz,late,ite_eq_left hk]
    exact ⟨le_rfl,zero_lt_one⟩

theorem Ready.first_loss (hk : 0 < k) (hu : k ≤ u) (hk' : k ≤ N)
    (hp : 0 < D.provisional k) : D.debit hp = 0 := by
  have ht := h.budget.provisional_step hk hk'
    (fun i hi => h.initial (hi.le.trans hu) (hi.le.trans hk'))
  exact zero_debit h.action h.cap h.nonneg h.budget.single h.one h.tax hk hp
    h.budget.small ht.2 (h.short k hk hu)

theorem Ready.advance (hn : n+1 ≤ N) (hy : survival (D.risk s) n ≠ 0) :
    D.Before ε (n+1) ∧ 0 < D.provisional (n+1) ∧
    ∀ i, 0 < i → i < n+1 → (1-ε)*D.sigma i * D.sigma (n+1-i) ≤ D.provisional (n+1) := by
  refine h.budget.until_stop hn h.chance ?_ hy
  intro i hi hp
  by_cases hu : i+1 ≤ u
  · exact Or.inr ((h.first_loss (by omega) hu (by omega) hp).le.trans (h.budget.info _))
  exact Or.inl (by rw [late,ite_eq_right hu])

theorem Ready.positive (hn : n+1 ≤ N) (hy : stop (D.risk s) n ≠ 0) :
    u < n+1 ∧ ∃ hp : 0 < D.provisional (n+1), s (n+1)/2 < D.debit hp := by
  have hp := (h.advance hn (left_ne_zero_of_mul hy)).2.1
  have he : D.risk s n ≠ 0 := right_ne_zero_of_mul hy
  rw [risk,dite_eq_left hp] at he
  have hu := lt_of_not_ge (fun hw => he (hazard_zero (h.chance n).1 hw))
  refine ⟨lt_of_not_ge (fun hx => ?_),hp,hu⟩
  rw [h.first_loss (by omega) hx hn hp] at hu
  linarith [(h.chance n).1]

end LinearCycles.Intervals.Model
end
