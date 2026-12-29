module

public import LinearCycles.SelectionProcess

/-! Verify the changing slope and both moment hypotheses at any active step from the accumulated account. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Process
open Lists Scheme Limits RoundData DirectedCycles
variable [Fintype V] {R : Process I V Ω} {s : State I V Ω} {τ : I → ℝ}
    {r₀ : (V × V → ℕ → ℝ) × (I → ℝ)} {ha : R.D.Trial s R.p}
    {v z : V} {q : Item Ω} {i j : I}

namespace Sized
variable (h : R.Sized)
include h

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem deep : 100*R.K ≤ R.d := by have := h.room; omega

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem adequate : R.L.Adequate R.S R.D :=
  Limits.adequate h.loss h.deep h.price h.strong

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem small_load (i : I) (v : V) (hv : v ∉ R.D.ends i) :
    R.L.cap i v ≤ smallLoad R.N := by
  have hn := h.loss.charge.pos
  have hh := h.deep
  have hk := h.loss.high
  refine (h.bulk i v hv).trans ?_
  rw [smallLoad,rpow_neg hn.le,show (12:ℝ) = ↑(12:ℕ) by norm_num,rpow_natCast,← one_div]
  exact rate_anti R.L.large (show 12 ≤ 2*R.d by omega)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem remaining_nn (hk : goal R.N/2 ≤ phase R.N R.p k) : 0 ≤ R.remaining k := by
  have hs : 0 < R.slope := firstSlope_pos h.alpha R.D₂
  have ht := h.controlled.2.2.2.2.2 k hk
  have hu : 0 ≤ elapsed R.N R.p R.scale k := h.controlled.1.elapsed_nn k
  rw [remaining]
  refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_right h.slope hu).trans ?_)
  rw [mul_assoc]
  exact mul_le_of_le_one_right hs.le (ht.trans (by norm_num))

omit [DecidableEq I] in
theorem current (hk : goal R.N < phase R.N R.p k)
    (hp : R.D.Principal R.T R.S.metric R.N R.p R.scale R.S.fog k s)
    (τ : I → ℝ) (r₀ : (V × V → ℕ → ℝ) × (I → ℝ)) (ha : R.D.Trial s R.p) :
    (R.data k s τ r₀ ha).Current k R.c R.M r₀.1 :=
  ⟨h.controlled,h.normalize,rfl,rfl,hk,hp⟩

variable (hc : (R.data k s τ r₀ ha).Current k R.c R.M r₀.1) (hr : R.invariant k s τ r₀)
include hc hr

theorem margin : (R.data k s τ r₀ ha).Margin R.B₁ :=
  ⟨thin h.loss h.deep (hr.bounds.strong h.strong),h.loss.multiplier,
    h.controlled.floor hc.before r₀.1,rfl,h.room⟩

theorem ready : (R.data k s τ r₀ ha).Ready := by
  let F := R.data k s τ r₀ ha
  have hw := h.margin hc hr
  have hf : F.S.Affordable F.D F.B F.s.item F.N :=
    hr.bounds.affordable (fun _ => (exp_pos _).le)
  have hu : F.S.Round F.D F.B F.T F.A F.N F.p F.θ F.s F.trial :=
    h.controlled.round hc.before hf hr.bounds.distant.bound h.pins hc.principal ha
      h.geo h.high h.area h.length (rate_anti R.L.large h.slow) h.few
  refine ⟨hu,h.endScale,?_,hr.bounds,hr.within h.budget h.controlled.1.clock hc.before,
    fun a _ => hu.first a,fun _ hv => hu.second hv h.loss h.slow hf hw.floor hw.strong,h.square⟩
  have he := h.remaining_nn (k := k+1) hc.later
  rw [next] at he
  exact sub_nonneg.mp he

end Sized
end Process

end LinearCycles.ListChoice
end
