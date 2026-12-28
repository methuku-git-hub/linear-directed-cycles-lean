module

public import LinearCycles.Reject

/-! Stationary comparison for successful turns. The profile G z u v
is the probability of visiting z on a walk from u to v. -/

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

def seen (T : Triple V) (G : V → Kernel V) (z : V) (u j v : V) : ℝ :=
  if T u j v = 0 then 0 else G z u v

structure Traffic (K : Kernel V) (G : V → Kernel V) (m : ℝ) : Prop where
  nonneg : ∀ z u v, 0 ≤ G z u v
  size : ∀ u v, ∑ z, G z u v ≤ m
  site : ∀ z, ∑ u, ∑ v, two (Q K) u v * G z u v ≤ m

theorem Traffic.seen_pos (g : Traffic K G m) (T : Triple V) (z u j v : V) :
    0 ≤ seen T G z u j v := by
  unfold seen; split
  · exact le_rfl
  exact g.nonneg _ _ _

theorem Traffic.seen_sum (g : Traffic K G m) (T : Triple V) (u j v : V) :
    (∑ z, seen T G z u j v) ≤ m := by
  refine le_trans (sum_le_sum ?_) (g.size u v)
  intro z _
  rw [seen]
  split
  · exact g.nonneg _ _ _
  exact le_rfl

variable (h : Frame X r K D τ B T E Z)
include h

theorem Frame.center_sum (u v : V) :
    B * (∑ j ∈ Z, T u j v) ≤ 2 * two (Q K) u v := by
  have hq := Q_stochastic h.st
  have hle : outer T u v ≤ two (Q K) u v :=
    sum_le_sum fun j _ => h.pr.le_full hq u j v
  have h₀ : 0 ≤ outer T u v := sum_nonneg fun _ _ => h.pr.nonneg _ _ _
  linarith [(le_abs_self _).trans (h.c.triples u v),mul_le_mul_of_nonneg_right h.small_sq h₀]

theorem Frame.center_pair (g : Traffic K G m) (z u v : V) :
    ∑ j ∈ Z, left (share T Z) u j * right (share T Z) j v * seen T G z u j v ≤
      8*B * (two (Q K) u v * G z u v) := by
  have hb := h.hb
  have hg := g.nonneg z u v
  calc
    _ ≤ ∑ j ∈ Z, 4*B^2 * T u j v * G z u v := by
      refine sum_le_sum fun j _ => ?_
      by_cases he : T u j v = 0
      · simp [seen,he]
      rw [seen,ite_eq_right he,(h.pr.discrete _ _ _).resolve_left he]
      apply mul_le_mul_of_nonneg_right _ hg
      have hq := (Q_stochastic h.st).nonneg u j
      exact (mul_le_mul (h.marginal_cap u j).1 (h.marginal_cap j v).2 (h.right0 _ _)
        (by positivity)).trans (le_of_eq (by ring))
    _ = 4*B * (B * ∑ j ∈ Z, T u j v) * G z u v := by
      rw [← Finset.sum_mul,← Finset.mul_sum]; ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h.center_sum u v) (by positivity : 0 ≤ 4*B)) hg).trans (le_of_eq (by ring))

theorem Frame.traffic (g : Traffic K G m) (z : V) :
    (∑ u, ∑ v, ∑ j ∈ Z, left (share T Z) u j * right (share T Z) j v * seen T G z u j v)
      ≤ 8*B*m := by
  have hb := h.hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.site z) (by positivity))
  simp_rw [Finset.mul_sum]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => h.center_pair g z u v

theorem Frame.next_traffic (g : Traffic K G m) (hm : 0 ≤ m) (u j : V) :
    (∑ v, right (share T Z) j v * (∑ z, seen T G z u j v)) ≤ 2*B*m := by
  calc
    _ ≤ ∑ v, 2*B*Q K j v*m := sum_le_sum fun v _ =>
      (mul_le_mul_of_nonneg_left (g.seen_sum _ _ _ _) (h.right0 _ _)).trans
        (mul_le_mul_of_nonneg_right (h.marginal_cap _ _).2 hm)
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,(Q_stochastic h.st).row,mul_one]

theorem Frame.prev_traffic (g : Traffic K G m) (hm : 0 ≤ m) (j v : V) :
    (∑ u, left (share T Z) u j * (∑ z, seen T G z u j v)) ≤ 2*B*m := by
  calc
    _ ≤ ∑ u, 2*B*Q K u j*m := sum_le_sum fun u _ =>
      (mul_le_mul_of_nonneg_left (g.seen_sum _ _ _ _) (h.left0 _ _)).trans
        (mul_le_mul_of_nonneg_right (h.marginal_cap _ _).1 hm)
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,(Q_stochastic h.st).col,mul_one]

end LinearCycles.Tests
end
