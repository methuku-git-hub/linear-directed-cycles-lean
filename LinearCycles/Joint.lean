module

public import LinearCycles.TallyBound

/-! The joint weights on an arc and its outside endpoint have the
two prescribed marginals at each center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

open Prune
variable {D τ B : ℝ} {K : Kernel V} {T : Triple V} {E : Digraph V} {o : V}

structure Frame (X : Digraph V) (r : ℕ) (K : Kernel V) (D τ B : ℝ)
    (T : Triple V) (E : Digraph V) (Z : Finset V) : Prop where
  vt : VertexTransitive X
  st : Stochastic X K
  span : Span X r K
  hb : 0 < B
  hp : 0 < τ
  small : τ ≤ 1/10^6
  pr : Pruned X (Q K) τ T E
  c : Centers K D τ B T E X Z

def joint (T : Triple V) (Z : Finset V) (o : V) (e : Arc V) (v : V) :=
  right (share T Z) e.1 v * left (share T Z) v e.2 / Kernel.mass T o

variable (h : Frame X r K D τ B T E Z)
include h

theorem Frame.small_sq : τ^2 ≤ 1/2 := by nlinarith [h.hp,h.small]

theorem Frame.pos (o : V) : 0 < Kernel.mass T o :=
  mass_positive h.pr (by linarith [h.small]) o

theorem Frame.left0 (a b : V) : 0 ≤ left (share T Z) a b :=
  sum_nonneg fun _ _ => share_nonneg h.pr _ _ _

theorem Frame.right0 (a b : V) : 0 ≤ right (share T Z) a b :=
  sum_nonneg fun _ _ => share_nonneg h.pr _ _ _

theorem Frame.marginals (o : V) :
    Marginals Z (arcWeight T Z o) (joint T Z o) (left (share T Z)) (right (share T Z)) := by
  have hm := (h.pos o).ne'
  have hs : τ^2 < 1 := by linarith [h.small_sq]
  refine ⟨fun e v => div_nonneg (mul_nonneg (h.right0 _ _) (h.left0 _ _)) (h.pos _).le,?_,?_,?_⟩
  · intro e; rw [arcWeight,conv,Finset.sum_div]; rfl
  · intro j u
    simp only [joint,← Finset.sum_div,← Finset.sum_mul,incoming_sum h.vt h.c h.pr h.hb hs o]
    field_simp
  intro j v
  simp only [joint,← Finset.sum_div,← Finset.mul_sum,outgoing_sum h.vt h.c h.pr h.hb hs o]
  field_simp

theorem Frame.joint_bound {e : Arc V} {u : V} (hj : joint T Z o e u ≠ 0) :
    (¬ E e.1 u ∧ Q K e.1 u ≠ 0) ∧ (¬ E u e.2 ∧ Q K u e.2 ≠ 0) := by
  have hr : right (share T Z) e.1 u ≠ 0 := by intro he; simp [joint,he] at hj
  have hl : left (share T Z) u e.2 ≠ 0 := by intro he; simp [joint,he] at hj
  have hl' := lt_of_le_of_ne (h.left0 _ _) (Ne.symm hl)
  have hr' := lt_of_le_of_ne (h.right0 _ _) (Ne.symm hr)
  have hl'' := hl'.trans_le (share_left h.c h.pr h.hb h.small_sq u e.2).2
  have hr'' := hr'.trans_le (share_right h.c h.pr h.hb h.small_sq e.1 u).2
  have ha := hl'.trans_le (share_upper h.c h.pr h.st h.hb h.small_sq u e.2).1
  have hb := hr'.trans_le (share_upper h.c h.pr h.st h.hb h.small_sq e.1 u).2
  refine ⟨⟨fun he => ?_, fun he => ?_⟩,fun he => ?_,fun he => ?_⟩
  · simp [(h.pr.removed _ _ he).2] at hr''
  · simp [he] at hb
  · simp [(h.pr.removed _ _ he).1] at hl''
  simp [he] at ha

theorem Frame.joint_loc {e : Arc V} {u : V} (hj : joint T Z o e u ≠ 0) :
    ReachWithin (undirected X) (3*r) e.1 u :=
  h.span.Q.under _ _ (h.joint_bound hj).1.2

theorem Frame.marginal_cap (u v : V) :
    left (share T Z) u v ≤ 2*B*Q K u v ∧ right (share T Z) u v ≤ 2*B*Q K u v := by
  have h' := share_upper h.c h.pr h.st h.hb h.small_sq u v
  have he : (1+2*τ^2)*B*Q K u v ≤ 2*B*Q K u v := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [h.small_sq]) h.hb.le) ((Q_stochastic h.st).nonneg _ _)
  exact ⟨h'.1.trans he,h'.2.trans he⟩

end LinearCycles.Tests
end
