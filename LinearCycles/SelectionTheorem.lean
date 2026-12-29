module

public import LinearCycles.ProcessBounds

/-! Selection by induction up to the first exit time, followed by a final disjoint choice and lifting through the initial erasures. -/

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
variable [∀ i, Nonempty (Ω i)] {J₀ : ℕ}

theorem advance : R.D.CanAdvance R.T R.S.metric R.N R.p R.scale R.S.fog R.invariant := by
  intro k hk s τ r₀ hv ha
  let F := R.data k s τ r₀ ha
  have hc := h.current hk hv.1 τ r₀ ha
  have hr := hv.2.2
  have hl : F.Local R.locations := ⟨h.ready hc hr,h.placed,h.close⟩
  have hp : F.Prices := ⟨h.price,h.weak,h.bulk⟩
  obtain ⟨x,H,f,t,cuts,hx,hs,hh,ht,hu⟩ := hc.successor hl hr (h.margin hc hr) hp
    h.loss h.signal h.budget h.adequate h.ends h.small_load
  refine ⟨x,H,f,t,(F.S.newSignal F.D F.B F.s.item F.P x,F.nextWeak cuts x),hx,hs,hh,ht,?_⟩
  unfold invariant
  rw [next]
  exact hu

theorem solve (hs : R.L.Start R.S R.D s R.N R.K J₀ R.D₂ R.c R.α)
    (he : s.past = ∅) : R.D.solution s := by
  have hh := h.room
  obtain ⟨t,ht,hl,hpr,hb,hc⟩ := hs.initialize h.alpha h.pins h.endScale
    (B₁ := R.B₁) (by omega) h.weak h.adequate h.controlled h.ends
  apply hl
  refine Lists.select h.controlled.1 h.pins h.loss.charge hs.short R.invariant
    ((fun _ _ => 0),(fun _ => 0)) hpr (ht.trans he) ?_ h.advance
  refine ⟨hb,fun _ => threshold_nn _,fun i _ => ?_⟩
  simpa only [remaining,elapsed,range_zero,sum_empty,mul_zero,sub_zero,budget_zero,slope]
    using hc i

theorem disjoint_choice (hs : R.L.Start R.S R.D s R.N R.K J₀ R.D₂ R.c R.α)
    (he : s.past = ∅) (hw : s.waiting = univ) :
    ∃ f : ∀ i, Ω i, (∀ i, 0 < s.weight i (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (R.D.sites i (f i)) (R.D.sites j (f j)) := by
  obtain ⟨f,hf,hd⟩ := h.solve hs he
  have hm (i : I) : i ∈ s.waiting := hw.symm ▸ mem_univ _
  exact ⟨f,fun i => (eligible_pos.mp (hf i (hm i))).1,fun i j => hd i (hm i) j (hm j)⟩

end Sized
end Process

end LinearCycles.ListChoice
end
