module

public import LinearCycles.EndEstimates

/-! The bounds needed at the start of a round, with a separate allowance for very distant pairs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

structure Gauge (V : Type) where
  dist : V → V → ℝ
  nn : ∀ v z, 0 ≤ dist v z
  self : ∀ v, dist v v = 0
  symm : ∀ v z, dist v z = dist z v
  triangle : ∀ v u z, dist v z ≤ dist v u + dist u z

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}
variable {D : Lists I V Ω} {i j : I} {v z : V} {s t : State I V Ω}
    {T : I → V → ℝ} {τ : I → ℝ} {c ε u : ℝ} {g : Gauge V}

def dust (N : ℕ) := (N:ℝ)^(-(3:ℝ)/10000)
def theta (N : ℕ) (p c : ℝ) (k : ℕ) := p * (6*c*phase N p k + dust N)
def elapsed (N : ℕ) (p c : ℝ) (k : ℕ) := ∑ j ∈ range k, theta N p c j

structure RoundScale (N : ℕ) : Prop where
  exit : ExitScale N
  time : TimeScale N
  absorb : 2*(pinCap N + goal N) ≤ dust N
  thin : dust N ≤ 1/2

theorem round_scale : ∀ᶠ N in atTop, RoundScale N := by
  filter_upwards [exit_scale,time_scale,
    scale_compare 4 (by norm_num : -(1:ℝ)/1000 < -3/10000),
    scale_compare 4 (by norm_num : -(10:ℝ) < -3/10000),
    scale_compare 2 (by norm_num : -(3:ℝ)/10000 < 0)] with N he ht ha hb hc
  rw [rpow_zero] at hc
  refine ⟨he,ht,?_,?_⟩
  · unfold pinCap goal dust
    linarith only [ha,hb]
  unfold dust
  linarith only [hc]

structure Principal (D : Lists I V Ω) (T : I → V → ℝ) (g : Gauge V) (N : ℕ)
    (p c ε : ℝ) (k : ℕ) (s : State I V Ω) : Prop where
  lower : ∀ i ∈ s.waiting, 8/10 ≤ rawAmount s i
  upper : ∀ i ∈ s.waiting, rawAmount s i ≤ 12/10
  ends : D.Capped s T
  bulk : ∀ i ∈ s.waiting, ∀ v ∉ D.ends i, D.site s i v ≤ smallLoad N
  pairs : ∀ v z, D.pairStrong s v z ≤ c*phase N p k*exp (-g.dist v z) + ε

omit [Fintype I] [DecidableEq I] in
theorem Principal.strong (hs : D.Principal T g N p c ε k s) (v : V) :
    D.throughStrong s v ≤ c*phase N p k + ε := by
  simpa only [diagonal,g.self,neg_zero,exp_zero,mul_one] using hs.pairs v v

structure Window (N : ℕ) (p c ε : ℝ) : Prop where
  scale : RoundScale N
  positive : 0 < p
  rate : p ≤ heavyCut N
  nn : 0 ≤ c
  small : 6*c ≤ 1/2
  error : 0 ≤ ε
  tiny : ε ≤ goal N

namespace Window
variable (h : Window N p c ε)
include h

theorem clock : Clock N p := h.scale.time.clock h.positive h.rate

theorem phase_range (k : ℕ) : 0 ≤ phase N p k ∧ phase N p k ≤ 1 := by
  have hn : 0 ≤ 1-pace N p := by linarith only [h.clock.decay.1]
  exact ⟨pow_nonneg hn k,pow_le_one₀ hn h.clock.decay.2.le⟩

theorem theta_nn (k : ℕ) : 0 ≤ theta N p c k := by
  have := h.positive
  have := h.nn
  have := (h.phase_range k).1
  unfold theta dust
  positivity

theorem theta_le (k : ℕ) : theta N p c k ≤ p := by
  refine mul_le_of_le_one_right h.positive.le ?_
  exact (add_le_add (mul_le_mul h.small (h.phase_range k).2
    (h.phase_range k).1 (by norm_num)) h.scale.thin).trans (by norm_num)

end Window
end Lists

end LinearCycles.ListChoice
end
