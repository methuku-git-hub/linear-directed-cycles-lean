module

public import LinearCycles.CenterScale

/-! From the growth dichotomy to actual sampled centers in the slow case. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real

def SampledScale {V : Type} [Fintype V] (X : Digraph V) (e : V) (u : ℕ) (τ : ℝ) :=
  ∃ r : ℕ, u^12 ≤ r ∧ r < u^60 ∧
    let K := uniformBall X e r
    let L := budget X e u r
    let D := (10*r : ℝ)^2 * L^10
    let B := (10*r : ℝ)^2 * L^5
    20000 * log u ≤ L ∧ growth (undirected X) e (20000*r) ≤ L ∧
    Stochastic X K ∧ Span X r K ∧
    (∀ a b, X a b → variation (two K) a b ≤ 1/10^4) ∧
    (∀ a b, K a b < D⁻¹) ∧ (∀ a, badMiddle K D a < 1/L) ∧
    ∃ T R Z, Prune.Pruned X (Q K) τ T R ∧ Centers K D τ B T R X Z

theorem slow_centers {V : Type} [Fintype V] {X : Digraph V} {e : V}
    {u : ℕ} {τ : ℝ} (ht : VertexTransitive X) (h : Scale u)
    (hτ : 0 < τ) (hs : τ ≤ 1/4) (hu : 400/τ^8 ≤ 20000*log u)
    (hv : SlowViolation X e u) : SampledScale X e u τ := by
  obtain ⟨r,hr,hr',hl,hg,hk,hsp,hd,hm,he⟩ := slow_kernel ht h hv
  refine ⟨r,hr,hr',hl,hg,hk,hsp,hd,hm,he,?_⟩
  exact centers_at_scale e ht hk (h.pos.trans_le ((h.self_le 12 (by decide)).trans hr))
    hsp hτ hs (by linarith [h.one]) (hu.trans hl)
    ((growth_mono _ _ (show 12*r ≤ 20000*r by omega)).trans hg)
    (fun a b => (hm a b).le) (fun a => (he a).le)

theorem fixed_centers {τ : ℝ} (hτ : 0 < τ) (hs : τ ≤ 1/4) (N : ℕ) :
    ∃ u ≥ N, Scale u ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (∃ C : Cycle X, δ * (Nat.card V : ℝ) ≤ C.length) ∨
        exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) ∨ SampledScale X e u τ := by
  obtain ⟨u₀,hu₀⟩ := fixed_scale
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (400 / τ^8))
  obtain ⟨u,hu,h⟩ := scale_exists (max (max N u₀) m)
  have hl : 400/τ^8 ≤ log u :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr h.pos)).mpr
      (hm.le.trans (by exact_mod_cast (le_max_right _ _).trans hu))
  obtain ⟨δ,hδ,hh⟩ := hu₀ u (by omega) h
  refine ⟨u,by omega,h,δ,hδ,?_⟩
  intro V _ X e hn hc ht
  exact (hh V X e hn hc ht).imp_right (Or.imp_right (slow_centers ht h hτ hs
    (by linarith [h.one])))

end LinearCycles
end
