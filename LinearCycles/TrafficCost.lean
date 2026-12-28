module

public import LinearCycles.Traffic

/-! The three moment estimates in the fixed-scale argument from the
one-turn probabilities and the stationary profile. -/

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
variable {m p : ℝ} {G : V → Kernel V}
variable [∀ e, Fintype (Ω e)] (P : ∀ e, Law (Ω e))
variable (C : Bool → ∀ e, Ω e → Prop)
  (y : (∀ e, Ω e) → Arc V → V)
  (s : (∀ e, Ω e) → Arc V → Arc V → Set V)

omit [Fintype V] [∀ e, Fintype (Ω e)] in
theorem miss_off (q : Turn V) (hn : ¬Legal Z W q) (x : ∀ e, Ω e) : miss C y s X Z W q x = 0 := by
  simp [miss,live,hn]

theorem visits_off (q : Turn V) (hn : ¬Legal Z W q) (z : V) :
    visits P C s Z W q z = 0 := by
  rw [visits,← (independent P).mean_const 0]
  apply Law.congr
  intro x _
  simp [visit,live,hn]

variable (h : Frame X r K D τ B T E Z)
include h

theorem Frame.cheap (hp : 0 < p) (hm : 0 ≤ m)
    (ht : τ ≤ 1/10^15) (hs : p*m^2 ≤ 1/10^24) (hw : LocalWalk y s X r)
    (g : Traffic K G m)
    (hf : ∀ q, misses P C y s X Z (arcWeight T Z o) q ≤ tally p (joint T Z o) (reject T) q)
    (hv : ∀ z q, visits P C s Z (arcWeight T Z o) q z ≤ tally p (joint T Z o) (seen T G z) q) :
    Cheap (extent X r) P (charge C y s X r Z (arcWeight T Z o) (p*B)) Z (arcWeight T Z o) p := by
  have hb := h.hb
  have ht' := h.hp
  have hn := weight_nonnegative (Z := Z) h.pr (by linarith [h.small]) o
  refine Tests.cheap P C y s (by positivity) hp hm ht hs hw hn ?_ ?_ ?_
  · intro e _
    have he := hn e.1 e.2
    refine (bound_inc (h.marginals o) e (misses_nonneg P C y s) ?_
      (reject_pos T) hf (fun _ he => h.next_failure he) (fun _ he => h.prev_failure he)).trans ?_
    · intro q hq
      rw [misses,← (independent P).mean_const 0]
      exact Law.congr _ (fun x _ => miss_off C y s q hq x)
    linarith [show 0 ≤ p^2 * B * τ * arcWeight T Z o e.1 e.2 by positivity]
  · intro e _
    have he := hn e.1 e.2
    have hc (q : Turn V) := (sum_le_sum (s := univ)
      (fun z _ => hv z q)).trans_eq (tally_sum p (joint T Z o) (seen T G) q)
    refine (bound_inc (h.marginals o) e (fun q => sum_nonneg fun v _ => visits_nonneg P C s q v)
      (fun q hq => sum_eq_zero fun z _ => visits_off P C s q hq z)
      (fun u j v => sum_nonneg fun z _ => g.seen_pos T z u j v) hc
      (fun u _ => h.next_traffic g hm u e.2) (fun v _ => h.prev_traffic g hm e.1 v)).trans ?_
    linarith [show 0 ≤ p^2 * B * m * arcWeight T Z o e.1 e.2 by positivity]
  intro z
  refine (bound_all (h.marginals o) (fun q hq => visits_off P C s q hq z)
    (g.seen_pos T z) (hv z) (h.traffic g z)).trans ?_
  linarith [show 0 ≤ p^2 * B * m by positivity]

end LinearCycles.Tests
end
