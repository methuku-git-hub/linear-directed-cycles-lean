module

public import LinearCycles.Span

/-! The five types of center-sampling tests. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L R : Kernel V}
open Prune

def LocalTest (X : Digraph V) (r : ℕ) (ρ : ℝ) (w : V → V → V → ℝ) : Prop :=
  (∀ a b v, w a b v ≠ 0 → b ∈ around X r a ∧ v ∈ around X r a) ∧
  (∀ a b v, 0 ≤ w a b v) ∧ (∀ a b, ∑ v, w a b v ≤ 2) ∧ (∀ a b v, w a b v ≤ ρ)

def rowTest (A : Kernel V) (a b v : V) := if b = a then A a v else 0
def diffTest (X : Digraph V) (A : Kernel V) (a b v : V) :=
  if X a b then |A a v - A b v| else 0
def exclTest (K A : Kernel V) (F : Mask V) (a b v : V) :=
  if K a b ≠ 0 ∧ F a b v then A b v else 0

variable {r s : ℕ} {ρ : ℝ} {F : Mask V}

theorem local_row (h : Stochastic X K) (hg : Span X r K) (hr : r ≤ s)
    (hp : 0 ≤ ρ) (hm : ∀ a b, K a b ≤ ρ) : LocalTest X s ρ (rowTest K) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b v e
    by_cases he : b = a
    · subst b
      simp only [rowTest,ite_true] at e
      exact ⟨mem_around.mpr (.refl _ _),mem_around.mpr ((hg.under a v e).mono hr)⟩
    exact (e (by simp [rowTest,he])).elim
  · intro a b v; unfold rowTest; split; exact h.nonneg _ _; exact le_rfl
  · intro a b; by_cases e : b = a <;> simp [rowTest,e,h.row]
  intro a b v; unfold rowTest; split; exact hm _ _; exact hp

theorem local_diff (h : Stochastic X K) (hg : Span X r K) (hr : 1+r ≤ s)
    (hp : 0 ≤ ρ) (hm : ∀ a b, K a b ≤ ρ) : LocalTest X s ρ (diffTest X K) := by
  have hle (a b v : V) : diffTest X K a b v ≤ K a v + K b v := by
    unfold diffTest
    split
    · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h.nonneg _ _),
        abs_of_nonneg (h.nonneg _ _)])
    exact add_nonneg (h.nonneg _ _) (h.nonneg _ _)
  refine ⟨?_,?_,?_,?_⟩
  · intro a b v e
    have he : X a b := by by_contra hn; exact e (by simp [diffTest,hn])
    have ha := ReachWithin.arc (show undirected X a b from Or.inl he)
    refine ⟨mem_around.mpr (ha.mono (by omega)),mem_around.mpr ?_⟩
    by_cases hn : K a v = 0
    · have h' : K b v ≠ 0 := by intro he'; exact e (by simp [diffTest,hn,he'])
      exact (ha.trans (hg.under b v h')).mono hr
    exact (hg.under a v hn).mono (by omega)
  · intro a b v; unfold diffTest; split; exact abs_nonneg _; exact le_rfl
  · intro a b
    refine (sum_le_sum (s := univ) fun v _ => hle a b v).trans ?_
    rw [sum_add_distrib,h.row,h.row]; norm_num
  intro a b v
  unfold diffTest
  split
  · exact abs_le.mpr ⟨by linarith [hm b v,h.nonneg a v],by linarith [hm a v,h.nonneg b v]⟩
  exact hp

theorem local_excl (h : Stochastic X L) (hg : Span X r K) (hg' : Span X s L)
    {d : ℕ} (hr : r+s ≤ d) (hm : ∀ a b, L a b ≤ ρ) :
    LocalTest X d ρ (exclTest K L F) := by
  have hle (a b v : V) : exclTest K L F a b v ≤ L b v := by
    unfold exclTest; split; exact le_rfl; exact h.nonneg _ _
  refine ⟨?_,?_,?_,fun a b v => (hle a b v).trans (hm b v)⟩
  · intro a b v e
    have he : K a b ≠ 0 := by intro he; exact e (by simp [exclTest,he])
    have h' : L b v ≠ 0 := by intro he; exact e (by simp [exclTest,he])
    exact ⟨mem_around.mpr ((hg.under _ _ he).mono (by omega)),
      mem_around.mpr (((hg.under _ _ he).trans (hg'.under _ _ h')).mono hr)⟩
  · intro a b v; unfold exclTest; split; exact h.nonneg _ _; exact le_rfl
  intro a b
  refine (sum_le_sum (s := univ) fun v _ => hle a b v).trans ?_
  rw [h.row]; norm_num

theorem local_relative {T : Triple V} {R' : Digraph V} {τ : ℝ}
    (h : Pruned X K τ T R') (hg : Span X r K) (hr : 2*r ≤ s)
    (hp : 0 ≤ ρ) (hm : ∀ a v b, T a v b ≤ ρ * outer T a b) :
    LocalTest X s ρ (relative T) := by
  refine ⟨?_,relative_pos h,fun a b => (relative_sum _ _ _).trans (by norm_num),relative_cap h hp hm⟩
  intro a b v e
  obtain ⟨h₁,h₂⟩ := relative_range h hg a b v e
  exact ⟨mem_around.mpr ((h₁.map id fun _ _ he => Or.inl he).mono hr),
    mem_around.mpr ((h₂.map id fun _ _ he => Or.inl he).mono (by omega))⟩

end LinearCycles.Kernel
end
