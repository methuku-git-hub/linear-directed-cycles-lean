module

public import LinearCycles.SplitBudget
public import LinearCycles.Hazard

/-! The mass estimates extend exactly as far as the first certain stop.
No information bound on the last law is used for its provisional estimate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {ε : ℝ} {r t : ℕ → ℝ} {N : ℕ}

def Continue (D : Model A V) (t : ℕ → ℝ) (n : ℕ) :=
  ∀ h : 0 < D.provisional n, D.debit h ≤ t n ∧ D.debit h < 1

def risk (s : ℕ → ℝ) (i : ℕ) :=
  if h : 0 < D.provisional (i+1) then hazard (s (i+1)) (D.debit h) else 1

variable {D}

theorem Budget.next_stage (h : Budget D ε r t N) (hn : n ≤ N)
    (hi : ∀ l < n, D.Stage ε r t l)
    (hc : 0 < n → D.Continue t n) : D.Stage ε r t n := by
  have hp : Paid D.law D.test (fun j => r j + t j) n := by
    by_cases he : 0 < n
    · have hh := (h.provisional_step he hn hi).1
      exact D.paid hh (h.local_cost n he hn (fun j hj => ⟨(hi j hj).1,(hi j hj).2.1⟩))
        (hc he hh).1
    intro k hk hk'
    omega
  refine ⟨?_,join_step D.law D.test_unit h.small
    (fun i => add_nonneg (h.radius i) (h.info i))
    (fun l hl => hl.eq_or_lt.elim (fun e => e.symm ▸ hp) (fun h' => (hi l h').2.2))
    (fun j hj => (hi j hj).2.1) (h.partial hn),hp⟩
  rcases (Nat.zero_le n).eq_or_lt with he|he
  · rw [← he,sigma,total_zero]; norm_num
  have hh := (h.provisional_step he hn hi).1
  rw [D.sigma_eq he hh]
  exact mul_pos (sub_pos.mpr (hc he hh).2) hh

theorem Budget.past (h : Budget D ε r t N) (hn : n ≤ N)
    (hc : ∀ l, 0 < l → l < n → D.Continue t l) :
    ∀ l < n, D.Stage ε r t l := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl
    exact h.next_stage (hl.le.trans hn) (fun k hk => ih k hk (hk.trans hl))
      (fun hk => hc l hk hl)

theorem risk_continue {s : ℕ → ℝ} (hs : 0 < s (k+1)) (hs' : s (k+1) ≤ 1)
    (hr : D.risk s k ≠ 1) (hm : ∀ h : 0 < D.provisional (k+1),
      s (k+1) ≤ t (k+1) ∨ D.debit h ≤ t (k+1)) : D.Continue t (k+1) := by
  intro h
  rw [risk,dite_eq_left h] at hr
  have hu : D.debit h < s (k+1) := lt_of_not_ge fun ha => hr (hazard_one hs ha)
  exact ⟨(hm h).elim (fun ha => hu.le.trans ha) id,hu.trans_le hs'⟩

theorem Budget.until_stop {s : ℕ → ℝ} (h : Budget D ε r t N)
    (hn : n+1 ≤ N) (hs : ∀ i, 0 < s (i+1) ∧ s (i+1) ≤ 1)
    (hm : ∀ i < n, ∀ h : 0 < D.provisional (i+1),
      s (i+1) ≤ t (i+1) ∨ D.debit h ≤ t (i+1))
    (hy : survival (D.risk s) n ≠ 0) :
    D.Before ε (n+1) ∧ 0 < D.provisional (n+1) ∧
      ∀ k, 0 < k → k < n+1 →
        (1-ε)*D.sigma k * D.sigma (n+1-k) ≤ D.provisional (n+1) := by
  have hc (l) (hl : 0 < l) (hl' : l < n+1) : D.Continue t l := by
    cases l with
    | zero => omega
    | succ i =>
      have hi : i < n := by omega
      exact risk_continue (hs i).1 (hs i).2 (Restriction.earlier hy i hi) (hm i hi)
  have hh := h.past hn hc
  exact ⟨fun l hl => ⟨(hh l hl).1,(hh l hl).2.1⟩,
    h.provisional_step (by omega) hn hh⟩

end LinearCycles.Intervals.Model
end
