module

public import LinearCycles.DegreeForecast

/-! Both marginal degree estimates apply at every vertex, including those outside the center set. The resulting forecasts apply to any disclosure set. -/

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
variable {S : Finset (Coordinate V)} {x : Draw X A} {i : Coordinate V} {d : ℝ}
variable (h : Frame X r K D τ m T E Z)
include h

theorem frame_totals (o v : V) :
    (∑ k ∈ Z, ∑ u, joint T Z o (v,k) u) ≤ 2*m ∧
    (∑ k ∈ Z, ∑ u, joint T Z o (k,v) u) ≤ 2*m := by
  constructor
  · rw [sum_comm]
    simp_rw [(h.marginals o).snd]
    refine (sum_le_sum (fun u _ => (h.marginal_cap v u).2)).trans_eq ?_
    rw [← Finset.mul_sum,show (∑ u, Q K v u) = 1 from (Q_stochastic h.st).row v,mul_one]
  rw [sum_comm]
  simp_rw [(h.marginals o).fst]
  refine (sum_le_sum (fun u _ => (h.marginal_cap u v).1)).trans_eq ?_
  rw [← Finset.mul_sum,show (∑ u, Q K u v) = 1 from (Q_stochastic h.st).col v,mul_one]

theorem forecast (a : Rates p (joint T Z o)) (hd : 1 ≤ p*m) (hx : sparse Z (p*m) x)
    (S : Finset (Coordinate V)) (i : Coordinate V) (t : Outcome X A i) (b : Arc V) :
    (reveal (sample P a) S (Function.update x i t)).mean (fun y =>
       (∑ k ∈ Z, taken y (b.2,k)) + ∑ k ∈ Z, taken y (k,b.1)) ≤ 20*(p*m) := by
  rw [Law.plus]
  have h₁ := update_degree P a (b := fun k => (b.2,k))
    (fun _ _ e => congrArg Prod.snd e) (hx b.2).1 (frame_totals h o b.2).1 S i t
  have h₂ := update_degree P a (b := fun k => (k,b.1))
    (fun _ _ e => congrArg Prod.fst e) (hx b.1).2 (frame_totals h o b.1).2 S i t
  linarith only [hd,h₁,h₂]

end LinearCycles.Sampling
end
