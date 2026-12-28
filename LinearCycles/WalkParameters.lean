module

public import LinearCycles.WalkEstimates

/-! Finite parameters in the required order. The lower threshold and the
scale work for every upper truncation, graph order and admissible tag exponent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real
variable {α ε : ℝ} {H m b C u L : ℕ}
variable {p : Plan} {n : ℕ}

def Start.plan (h : Start α ε H) (hb : 20 ≤ b) (u L n : ℕ) : Plan where
  radius := u^60
  cutoff := gapStart u
  horizon := 4*n^2
  sizes := levels H L
  power := b
  prob := h.law hb L
  beta := α/4000
  score := score α

structure Calibrated (p : Plan) (α ε : ℝ) (H C u n L b : ℕ) : Prop where
  wide : Wide α ε u
  bounds : Bounds p α ε H (shortEnd u) C
  radius : p.radius = u^60
  cutoff : p.cutoff = gapStart u
  horizon : p.horizon = 4*n^2
  sizes : p.sizes = levels H L
  power : p.power = b
  beta : p.beta = α/4000
  score_eq : p.score = score α

theorem calibrate (h : Start α ε H) (hw : Wide α ε u) (hc : 3 ≤ C) (hb : 20 ≤ b)
    (n L : ℕ) : Calibrated (h.plan hb u L n) α ε H C u n L b := by
  have ha := hw.alpha
  refine ⟨hw,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨ha,hw.eps.le,hw.small,?_,?_,sparse_levels H L,hb,fun _ hi => (level_iff.mp hi).1,
    h.pos,h.mean,hw.short.1,hc,hw.gap.2,hw.long,
    fun i => (score_bounds hw.upper i).1,fun i => (score_bounds hw.upper i).2,?_⟩
  · change 0 < α/4000
    positivity
  · change α/4000 ≤ α/2000
    linarith
  · simp only [Start.plan]
    linarith [h.cost,hw.tail,hw.short.2]

theorem parameters (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ H U : ℕ, ∀ u ≥ U, ∀ C ≥ 3, ∀ b ≥ 20, ∀ n L, ∃ p, Calibrated p α ε H C u n L b := by
  obtain ⟨H,h⟩ := start_exists ha he
  obtain ⟨U,hw⟩ := wide_exists ha ha' he he'
  exact ⟨H,U,fun u hu C hc b hb n L => ⟨_,calibrate h (hw u hu) hc hb n L⟩⟩

theorem Calibrated.min (h : Calibrated p α ε H C u n L b) :
    p.cutoff ≤ shortEnd u := h.cutoff.trans_le h.wide.min_length.2

theorem Calibrated.floor (h : Calibrated p α ε H C u n L b) :
    10^5 < shortEnd u := by
  have h₁ := h.min
  rw [h.cutoff] at h₁
  have ht := h.wide.log_big.1.trans h.wide.gap.1
  have he : 10^6 ≤ gapStart u := by exact_mod_cast ht
  omega

theorem Calibrated.long (h : Calibrated p α ε H C u n L b) (hm : shortEnd u < m) :
    Long α m := h.bounds.long m (by have := h.min; omega)

end LinearCycles.Pieces
end
