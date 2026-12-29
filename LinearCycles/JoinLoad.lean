module

public import LinearCycles.JoinBridge
public import LinearCycles.TurnLoad

/-! Charge only successful consecutive turns on three distinct arcs. The distinctness restriction can be removed from the nonnegative comparison sum. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {f g : A → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V} {e h k : Arc V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (hF : Frame X r K D τ m T E Z)
  (he : ∀ u j v, P.rejected u j v → T u j v = 0)
  (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)

def joinedLoad (Z : Finset V) (W : Kernel V) (T : Triple V) (f g : A → ℝ)
    (e k : Arc V) (x : Draw X A) :=
  if e = k then 0 else
    load Z W T f x (e,middleArc e k) * load Z W T g x (middleArc e k,k)

omit [Fintype V] [Fintype A] in
theorem joined_nonneg (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (e k : Arc V) (x : Draw X A) :
    0 ≤ joinedLoad Z W T f g e k x := by
  unfold joinedLoad
  split
  · exact le_rfl
  exact mul_nonneg (load_nn hf) (load_nn hg)

variable (a' : Rates p (joint T Z o))

include hF hf hg

theorem joined_label_bound (e k : Arc V) :
    (independent (sample P a')).mean (joinedLoad Z (arcWeight T Z o) T f g e k) ≤
      8*p^3 * pairedLabel P (joint T Z o) T f g e (middleArc e k) k := by
  have hn : 0 ≤ 8*p^3 * pairedLabel P (joint T Z o) T f g e (middleArc e k) k :=
    mul_nonneg (by have := a'.rate; positivity) (paired_nn P hF hf hg _ _ _)
  unfold joinedLoad
  by_cases h : e = k
  · simpa only [ite_eq_left h,mean_const] using hn
  by_cases h₁ : Legal Z (arcWeight T Z o) (e,middleArc e k)
  · by_cases h₂ : Legal Z (arcWeight T Z o) (middleArc e k,k)
    · simp only [ite_eq_right h,load,record,ite_eq_left h₁,ite_eq_left h₂]
      exact (shared_label P a' T f g h₁.2.2.2 h₂.2.2.2 h).le
    simpa only [ite_eq_right h,load_off h₂,mul_zero,mean_const] using hn
  simpa only [ite_eq_right h,load_off h₁,zero_mul,mean_const] using hn

include he

theorem joined_estimate :
    (∑ e ∈ Z ×ˢ Z, ∑ k ∈ Z ×ˢ Z,
      (independent (sample P a')).mean (joinedLoad Z (arcWeight T Z o) T f g e k)) ≤
       4096*p^3*m^2 * joinedBill P f g := by
  refine le_trans (sum_le_sum fun e _ => sum_le_sum fun k _ =>
    joined_label_bound P hF hf hg a' e k) ?_
  simp only [← Finset.mul_sum]
  have hp := a'.rate
  exact (mul_le_mul_of_nonneg_left (joined_bridge P (o := o) hF he hf hg)
    (by positivity : 0 ≤ 8*p^3)).trans_eq (by ring)

end LinearCycles.Sampling
end
