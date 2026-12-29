module

public import LinearCycles.PartnerSets

/-! Use a conditional moment estimate at one arc. The sum of the weights of the two orders on each partner bounds the overlap parameter. -/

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
variable (b : Arc V) {t : Turn V}
variable {θ : ℝ} {Y : Turn V → Draw X A → ℝ}

theorem row_tail (ht : 0 < θ) (hL : 0 < L)
    (hn : ∀ q x, 0 ≤ Y q x) (hu : ∀ q x, Y q x ≤ L)
    (hd : ∀ q, Depends (coordinates q) (Y q))
    (he : ∀ u, (atArc P a b u).mean (fun x => ∑ q with b ∈ ends q, Y q x) ≤ θ) :
    (independent (sample P a)).prob (fun x => 10*θ ≤ ∑ q with b ∈ ends q, Y q x) ≤
      Real.exp (-(10*θ/(2*(2*L)))) := by
  let f := fun q (x : Draw X A) => if b ∈ ends q then Y q x else 0
  have hm (x : Draw X A) : ∑ q ∈ univ.filter (fun q => b ∈ ends q), Y q x = ∑ q, f q x :=
    by rw [Finset.sum_filter]
  have h₁ (q : Turn V) (x : Draw X A) : 0 ≤ f q x ∧ f q x ≤ L := by
    by_cases hq : b ∈ ends q <;> simp [f,hq,hL.le,hn,hu]
  have h₂ (q : Turn V) : Depends (touched b q) (f q) := by
    by_cases hq : b ∈ ends q
    · simpa only [touched,f,ite_eq_left hq] using hd q
    intro x y _
    simp [f,hq]
  have h₃ (q : Turn V) (x : Draw X A) :
      ∑ t with ¬Disjoint (via b q) (via b t), f t x ≤ 2*L :=
    via_cap b (fun t => f t x) hL.le (fun t => (h₁ t x).2) (fun t ht => ite_eq_right ht) q
  have ht' (u : Choice X) : (atArc P a b u).mean (fun x => ∑ q, f q x) ≤ 10*θ/10 := by
    simp_rw [← hm]
    linarith only [he u]
  simp_rw [hm]
  rw [Law.prob,← atArc_mean P a b]
  refine le_trans (Law.mono _ (g := fun _ => Real.exp (-(10*θ/(2*(2*L))))) ?_) (Law.mean_const _ _).le
  intro u
  refine pinned_tail (via b) (sample P a) (touched b) (.inl b)
    (Function.update (blank X A) (.inl b) u)
    (fun q x => (h₁ q x).1) h₂ (via_disjoint b) ?_ (by positivity) (by positivity) (ht' u)
  intro q x
  specialize h₃ q x
  simp only [sum_filter] at h₃ ⊢
  exact le_trans (sum_le_sum fun t _ => by by_cases h : Disjoint (via b q) (via b t) <;>
    simp [h]) h₃

theorem atArc_choice (u : Choice X) {x : Draw X A} (hx : (atArc P a b u).mass x ≠ 0) :
    choices x b = u := by
  unfold atArc at hx
  have h := reveal_support _ _ _ _ hx (.inl b) (mem_singleton_self _)
  exact h.symm.trans (Function.update_self (.inl b) (show Outcome X A (.inl b) from u) (blank X A))

end LinearCycles.Sampling
end
