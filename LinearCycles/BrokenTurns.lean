module

public import LinearCycles.ResidualMean

/-! The failure test needs only the two arc outcomes. Summing both orientations at an arc pays at most eight times the pruning error times the degree and the sampling probability. -/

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
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}
variable (Z : Finset V) (W : Kernel V) (T : Triple V)

theorem through_inc (b : Arc V) (f : Turn V → ℝ) : through ends f b = inc b f := by
  simp only [through,inc,sum_filter]
  exact sum_congr rfl fun q _ => by by_cases h : b ∈ ends q <;> simp [h]

def broken (q : Turn V) (x : Draw X A) : ℝ :=
  if Legal Z W q then weigh X q (fun u v _ => reject T u q.1.2 v)
    (choices x q.1) (choices x q.2) else 0

omit [Fintype V] [Fintype A] in
theorem broken_nn (q : Turn V) (x : Draw X A) : 0 ≤ broken Z W T q x := by
  simp only [broken,weigh,reject]
  repeat' first | split | exact le_rfl | exact zero_le_one

omit [Fintype V] [Fintype A] in
theorem broken_dep (q : Turn V) : Depends (Ω := Outcome X A) (coordinates q) (broken Z W T q) := by
  intro x y h
  simp only [broken,choices,h (.inl q.1) (by simp [coordinates]),h (.inl q.2) (by simp [coordinates])]

variable {Z W T}

theorem broken_mean (hl : Legal Z W q) :
    (independent (sample P a)).mean (broken Z W T q) = tally p J (reject T) q := by
  let F := fun u v (_ : GroupOf X) => reject T u q.1.2 v
  have hh := both_mean X a q hl.2.2.2 F
  rw [pair_mean _ _ _ hl.2.2.2] at hh
  simp only [F,Law.mean_const] at hh
  unfold broken
  simp only [ite_eq_left hl]
  exact (two_draws (sample P a) (.inl q.1) (.inl q.2) (Sum.inl_injective.ne hl.2.2.2)
    (weigh X q F)).trans hh

omit [Fintype V] [Fintype A] in
theorem broken_off (hl : ¬Legal Z W q) (x : Draw X A) : broken Z W T q x = 0 := ite_eq_right hl

variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
include h

theorem broken_total (b : Arc V) :
    through ends (fun q => (independent (sample P a₀)).mean
      (broken Z (arcWeight T Z o) T q)) b ≤ activity p (joint T Z o) b * (8*τ*(p*m)) := by
  have off (q : Turn V) (hl : ¬Legal Z (arcWeight T Z o) q) :
      (independent (sample P a₀)).mean (broken Z (arcWeight T Z o) T q) = 0 :=
    (Law.congr _ (fun x _ => broken_off hl x)).trans (Law.mean_const _ _)
  rw [through_inc]
  refine (bound_inc (p := p) (h.marginals o) b (fun q => Law.ge_zero _ (broken_nn _ _ _ q)) off
    (reject_pos T) ?_ (fun _ he => h.next_failure he) (fun _ he => h.prev_failure he)).trans_eq ?_
  · intro q
    by_cases hl : Legal Z (arcWeight T Z o) q
    · exact (broken_mean P a₀ hl).le
    rw [off q hl]
    exact tally_pos (h.marginals o) p (reject_pos T) q
  rw [activity,(h.marginals o).norm]
  ring

end LinearCycles.Sampling
end
