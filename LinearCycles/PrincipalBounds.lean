module

public import LinearCycles.Principal

/-! Obtain the sampling law, aggregate visit probabilities, and the terminal hypotheses from the principal bounds and the end accounts. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}
variable {D : Lists I V Ω} {i j : I} {v z : V} {s t : State I V Ω}
    {T : I → V → ℝ} {τ : I → ℝ} {c ε u : ℝ} {g : Gauge V}
variable [Fintype V] (h : Window N p c ε) (ht : D.Pins T N)
  (hs : D.Principal T g N p c ε k s) (hp : Protected T p N k s τ)
  (hk : goal N / 2 ≤ phase N p k)

namespace Principal
include h ht hs

include hp hk in
omit [DecidableEq I] in
theorem trial : D.Trial s p :=
  ⟨hp.ample ht hs.ends (h.scale.time.allowed h.positive h.rate hk) hs.lower,
    h.positive,h.clock.half.trans (by norm_num)⟩

include hp hk in
omit [DecidableEq I] in
theorem finish (hd : D.Short N) (he : phase N p k ≤ goal N) : D.Exit s N := by
  refine ⟨hd,hs.lower,fun _ hi => hp.skip ht hs.ends
    (h.scale.time.allowed h.positive h.rate hk) hi,
    fun _ hi _ hv => (hs.ends _ hi _ hv).trans (ht.peak _ _),hs.bulk,hs.ends.total ht,?_⟩
  intro v
  refine (hs.strong v).trans ?_
  have ha : c*phase N p k ≤ goal N :=
    (mul_le_of_le_one_left (h.phase_range k).1 (by linarith only [h.small])).trans he
  change _ ≤ 2 * goal N
  linarith only [ha,h.tiny]

theorem load (ha : D.Trial s p) (v : V) :
    Rejection.labelLoad ha.law D.offered v ≤ theta N p c k := by
  have hu := (D.through_all s v).trans (add_le_add (hs.ends.total ht v) (hs.strong v))
  refine (ha.visits v).trans ?_
  rw [theta,mul_comm 2,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.positive.le
  linarith only [hu,h.tiny,h.scale.absorb,mul_nonneg h.nn (h.phase_range k).1]

theorem sparse (ha : D.Trial s p) : ha.Sparse :=
  fun v => (hs.load h ht ha v).trans (h.theta_le k)

end Principal

def eitherStrong (D : Lists I V Ω) (v z : V) (i : I) (a : Option (Ω i)) :=
  v ∈ D.offered i a ∧ z ∈ D.offered i a ∧ (D.strong i v ∨ D.strong i z)

namespace Trial
variable (ha : D.Trial s p)

omit [Fintype V] [Fintype I] in
theorem both_orders (i : I) (v z : V) :
    (ha.law i).prob (D.eitherStrong v z i) ≤
      (if D.strong i v then (ha.law i).prob (fun a => v ∈ D.offered i a ∧ z ∈ D.offered i a) else 0) +
      (if D.strong i z then (ha.law i).prob (fun a => z ∈ D.offered i a ∧ v ∈ D.offered i a) else 0) := by
  have hn := ((ha.law i).prob_range (fun a => z ∈ D.offered i a ∧ v ∈ D.offered i a)).1
  unfold eitherStrong
  by_cases hv : D.strong i v
  · simp only [hv,true_or,and_true,↓reduceIte]
    refine le_add_of_nonneg_right ?_
    split <;> [exact hn; exact le_rfl]
  by_cases hz : D.strong i z
  · simp only [hv,hz,false_or,and_true,↓reduceIte,zero_add]
    exact le_of_eq (congrArg (ha.law i).prob (funext fun a => propext and_comm))
  simp [hv,hz,Law.prob]

include hs h in
omit [Fintype V] in
theorem pair_load (v z : V) :
    ∑ i, (ha.law i).prob (D.eitherStrong v z i) ≤
      theta N p c k * exp (-g.dist v z) + 6*p*ε := by
  refine (sum_le_sum fun i _ => ha.both_orders i v z).trans ?_
  rw [sum_add_distrib]
  have hp' := h.positive
  have h₁ := (ha.strong_pair v z).trans
    (mul_le_mul_of_nonneg_left (hs.pairs v z) (by positivity))
  have h₂ := (ha.strong_pair z v).trans
    (mul_le_mul_of_nonneg_left (hs.pairs z v) (by positivity))
  rw [g.symm z v] at h₂
  have hc := h.nn
  have hf := (h.phase_range k).1
  have he := h.error
  have hd : 0 ≤ dust N := by unfold dust; positivity
  unfold theta
  linarith only [h₁,h₂,mul_nonneg hp'.le he,
    show 0 ≤ p*c*phase N p k * exp (-g.dist v z) by positivity,
    show 0 ≤ p*dust N * exp (-g.dist v z) by positivity]

end Trial
end Lists

end LinearCycles.ListChoice
end
