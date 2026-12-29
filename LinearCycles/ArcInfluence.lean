module

public import LinearCycles.PartnerLoad

/-! Condition on a single arc coordinate. The expected charges summed over all arcs count every turn twice. This bounds the reservation probability at each site. -/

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
variable (Z : Finset V) (W : Kernel V) (T : Triple V) (F : A → V → ℝ) (d : ℝ)

def influence (b : Arc V) (u : Choice X) (v : V) :=
  (atArc P a b u).mean (fun x => incident Z W T (fun z => F z v) x b) / d

theorem influence_nn (hn : ∀ z v, 0 ≤ F z v) (hd : 0 ≤ d) (b : Arc V) (u : Choice X) (v : V) :
    0 ≤ influence P a Z W T F d b u v :=
  div_nonneg ((atArc P a b u).ge_zero fun _ => sum_nonneg fun _ _ =>
    load_nn (fun z => hn z v)) hd

theorem influence_zero (b : Arc V) (v : V) :
    influence P a Z W T F d b none v = 0 := by
  have he : (atArc P a b none).mean (fun x => incident Z W T (fun z => F z v) x b) = 0 := by
    refine ((atArc P a b none).congr (g := fun _ => 0) ?_).trans (Law.mean_const _ _)
    intro y hy
    unfold atArc at hy
    have h := reveal_support _ _ _ _ hy (.inl b) (mem_singleton_self _)
    have hy' : choices y b = none := h.symm.trans
      (Function.update_self (.inl b) (show Outcome X A (.inl b) from (none : Choice X)) (blank X A))
    exact incident_empty (by simp [taken,hy',color])
  exact (congrArg (· / d) he).trans (zero_div _)

theorem influence_mean (v : V) :
    (∑ b, (arcLaw X a b).mean (fun u => influence P a Z W T F d b u v)) =
      2 * ((∑ q, cost P a Z W T q (fun z => F z v)) / d) := by
  simp only [influence,div_eq_mul_inv,Law.scale_right]
  simp_rw [atArc_mean P a,← Finset.sum_mul]
  rw [← Law.sum]
  simp_rw [incident_sum]
  rw [Law.scale,Law.sum,mul_assoc]
  rfl

variable {Z T F}
variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
include h
theorem influence_total (hd : 1 ≤ p*m) (hL : 0 ≤ L)
    (hn : ∀ z v, 0 ≤ F z v) (hf : ∀ z, ∑ v, F z v ≤ L) (b : Arc V) (u : Choice X) :
    ∑ v, influence P a₀ Z W T F (p*m) b u v ≤ 20*L := by
  unfold influence
  rw [← Finset.sum_div,← Law.sum,div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)]
  simp_rw [incident_sites]
  exact (atArc_cap P h a₀ W hd hL (fun z => sum_nonneg fun v _ => hn z v) hf b u).trans_eq (by ring)

theorem influence_site (he : ∀ u j v, P.rejected u j v → T u j v = 0)
    (hn : ∀ z v, 0 ≤ F z v) (v : V) :
    (∑ b, (arcLaw X a₀ b).mean (fun u =>
      influence P a₀ Z (arcWeight T Z o) T F (p*m) b u v)) ≤ 128*p*P.bill (fun z => F z v) := by
  rw [influence_mean]
  exact (mul_le_mul_of_nonneg_left (sample_charge P h he a₀ (fun z => hn z v))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end LinearCycles.Sampling
end
