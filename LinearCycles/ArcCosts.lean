module

public import LinearCycles.TurnEvent

/-! The law actually used on the sampled arcs meets the required
bounds on the costs of failed turns and intersections. -/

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
variable {J : Arc V → V → ℝ} {p : ℝ}
  {e f : Arc V}
variable (h : Frame X r K D τ B T E Z)
include h

theorem Frame.miss_cost (b : Rates p (joint T Z o)) (q : Turn V) :
    misses (arcLaw X b) (color X) (loc X) (track X r T (joint T Z o)) X Z (arcWeight T Z o) q ≤
      tally p (joint T Z o) (reject T) q := by
  refine event_bound X b q
    (fun x => failed X (loc X x) (track X r T (joint T Z o) x) q)
    (fun u v _ => T u q.1.2 v = 0) (reject T) (reject_pos T) ?_ ?_
  · intro u v
    rw [prob,mean_const]; rfl
  intro x hl he hf ha
  by_contra ht
  exact ha.2 (h.realized x q.1 q.2 ⟨hl.2.2.2,he,hf,ht⟩)

theorem Frame.site_cost (b : Rates p (joint T Z o)) (z : V) (q : Turn V) :
    visits (arcLaw X b) (color X) (track X r T (joint T Z o)) Z (arcWeight T Z o) q z ≤
      tally p (joint T Z o) (seen T (profile X (6*r)) z) q := by
  refine event_bound X b q
    (fun x => z ∈ track X r T (joint T Z o) x q.1 q.2)
    (fun u v g => T u q.1.2 v ≠ 0 ∧ z ∈ routeSet X (6*r) g u v)
    (seen T (profile X (6*r)) z)
    ((profile_traffic h.vt h.st (t := 6*r) le_rfl).seen_pos _ _) ?_ ?_
  · intro u v
    by_cases he : T u q.1.2 v = 0
    · simp [seen,he,prob]
    simp [seen,profile,he]
  intro x _ _ _ ha
  rw [track] at ha
  split at ha
  next hc => exact ⟨hc.2.2.2,ha⟩
  exact False.elim ha

theorem Frame.rates (o : V) (hp : 0 < p) (hm : ∀ a b, K a b ≤ D⁻¹)
    (hD : 0 < D) (hs : 4*p*B^2 ≤ D) : Rates p (joint T Z o) := by
  have hh := h.marginals o
  refine ⟨hp,hh.nonneg,?_⟩
  intro e
  rw [hh.norm]
  have ha := weight_upper h.c h.pr h.st h.hb h.hp h.small o e.1 e.2
  have hb := h.hb
  have ht := h.hp
  have hv : two (Q K) e.1 e.2 ≤ D⁻¹ := conv_max (Q_stochastic h.st) (Q_max h.st hm) _ _
  refine le_trans (mul_le_mul_of_nonneg_left
    (ha.trans (mul_le_mul_of_nonneg_left hv (by positivity))) (by positivity)) ?_
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hD,one_mul]
  refine le_trans ?_ hs
  linarith [show 0 ≤ p*B^2 by positivity, mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ p*B^2)]

theorem Frame.intensity (b : Rates p (joint T Z o)) :
    Intensity (arcLaw X b) (color X) Z (arcWeight T Z o) p := by
  intro e _ d
  rw [arcLaw_color,(h.marginals o).norm]

theorem Frame.cost (b : Rates p (joint T Z o)) {m : ℝ}
    (hm : ((6*r : ℕ) : ℝ)+1 ≤ m) (ht : τ ≤ 1/10^15) (hs : p*m^2 ≤ 1/10^24) :
    Cheap (extent X r) (arcLaw X b)
      (charge (color X) (loc X) (track X r T (joint T Z o)) X r Z (arcWeight T Z o) (p*B))
        Z (arcWeight T Z o) p :=
  Frame.cheap _ _ _ _ h b.rate (by linarith) ht hs (h.track_local o)
    (profile_traffic h.vt h.st hm) (h.miss_cost b) (h.site_cost b)

end LinearCycles.Tests
end
