module

public import LinearCycles.TakenSupport
public import LinearCycles.RowTail
public import LinearCycles.BrokenTurns

/-! Positive atoms of an arc conditional law stay in the original support. On a supported draw, a legal turn on two activated arcs either has an actual record or pays one failure. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable {r : ℕ} {D τ m : ℝ} {T₀ : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {x y : Draw X A}
variable (h : Frame X r K D τ m T₀ E Z) (a₀ : Rates p (joint T₀ Z o))

variable {b : Arc V} {q : Turn V} {W : Kernel V} {z : A} {f : A → ℝ}

theorem conditional_support (hx : (independent (sample P a)).mass x ≠ 0)
    (hy : (atArc P a b (choices x b)).mass y ≠ 0) :
    (independent (sample P a)).mass y ≠ 0 := by
  let w := Function.update (blank X A) (.inl b) (show Outcome X A (.inl b) from choices x b)
  have hh := reveal_mul_mass (sample P a) {.inl b} w y
  rw [ite_eq_left (reveal_support _ _ _ _ hy),prod_singleton] at hh
  rw [← hh]
  apply mul_ne_zero hy
  unfold w
  rw [Function.update_self]
  exact arc_support P a hx b

omit [Fintype A] [Fintype V] in
theorem active_pair (hz : record Z W T₀ q x = some z) :
    Legal Z W q ∧ choices x q.1 ≠ none ∧ choices x q.2 ≠ none := by
  unfold record pick at hz
  split at hz <;> [skip; contradiction]
  split at hz <;> [skip; contradiction]
  split at hz <;> [skip; contradiction]
  next h₁ h₂ h₃ =>
    obtain ⟨_,_,_,h₂⟩ := h₂
    obtain ⟨_,_,_,h₃⟩ := h₃
    exact ⟨h₁,by rw [h₂]; simp,by rw [h₃]; simp⟩

omit [Fintype V] [Fintype A] in
theorem load_witness (hz : load Z W T₀ f x q ≠ 0) :
    ∃ z, record Z W T₀ q x = some z ∧ f z ≠ 0 := by
  unfold load at hz
  cases he : record Z W T₀ q x with
  | none => rw [he] at hz; exact (hz rfl).elim
  | some z => rw [he] at hz; exact ⟨z,rfl,hz⟩

include h in
theorem failure_exact (he : ∀ u j v, P.rejected u j v → T₀ u j v = 0)
    (hx : (independent (sample P a₀)).mass x ≠ 0) (hl : Legal Z W q)
    (h₁ : ∃ d, color X d q.1 (choices x q.1)) (h₂ : ∃ d, color X d q.2 (choices x q.2)) :
    broken Z W T₀ q x = if record Z W T₀ q x = none then 1 else 0 := by
  simp only [broken,weigh,record,pick,ite_eq_left hl,ite_eq_left h₁,ite_eq_left h₂,reject]
  by_cases ht : T₀ (endpoint q.1 (choices x q.1)) q.1.2 (endpoint q.2 (choices x q.2)) = 0
  · simp [ht]
  obtain ⟨z,hz,_⟩ := reaches P h he ht (seed_support P a₀ x hx q _ _)
  simp [ht,hz]

end LinearCycles.Sampling
end
