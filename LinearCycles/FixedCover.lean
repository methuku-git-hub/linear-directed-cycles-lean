module

public import LinearCycles.Counted

/-! The bounded-scale alternative includes a single family of cut
tests with local counts uniform over the order of the graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real Region
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {τ : ℝ}

def CoverScale (X : Digraph V) (e : V) (u : ℕ) (τ : ℝ) :=
  ∃ r : ℕ, u^12 ≤ r ∧ r < u^60 ∧
    let K := uniformBall X e r
    let L := budget X e u r
    let D := (10*r : ℝ)^2 * L^10
    let B := (10*r : ℝ)^2 * L^5
    10^6 ≤ L ∧ growth (undirected X) e (20000*r) ≤ L ∧
    Stochastic X K ∧ Span X r K ∧
    (∀ a b, X a b → variation (two K) a b ≤ 1/10^4) ∧
    (∀ a b, K a b < D⁻¹) ∧ (∀ a, badMiddle K D a < 1/L) ∧
    ∃ T R Z, Prune.Pruned X (Q K) τ T R ∧ Centers K D τ B T R X Z ∧
      Network X r τ B Z (arcWeight T Z e) ∧
      Counted X r B L Z (arcWeight T Z e) (around X (3*r) e).card (decoder K D B R Z T e)

theorem cover_scale {e : V} {u : ℕ} (hu : 10^6 ≤ log u) (hs : Scale u)
    (hτ : 0 < τ) (hp : τ ≤ 1/10^6) (ht : VertexTransitive X)
    (h : NetworkScale X e u τ) : CoverScale X e u τ := by
  obtain ⟨r,hr,hr',hl,hg,hk,hsp,hd,hm,he,T,R,Z,hT,hZ,hw⟩ := h
  let L := budget X e u r
  let D := (10*r : ℝ)^2 * L^10
  let B := (10*r : ℝ)^2 * L^5
  have h₁ : 10^6 ≤ L := by unfold L; linarith
  have h₂ : 1 ≤ L := by linarith
  have h₀ : 0 < L := by linarith
  have hr₀ := hs.pos.trans_le ((hs.self_le 12 (by decide)).trans hr)
  have hb : 0 < B := by unfold B; positivity
  have hbd : B ≤ D := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂
    (by decide : 5 ≤ 10)) (by positivity)
  have hD := hb.trans_le hbd
  refine ⟨r,hr,hr',h₁,hg,hk,hsp,hd,hm,he,T,R,Z,hT,hZ,hw,
    counted ht hZ hT hk hb hτ hp hD hsp e ?_ hd (by change 36 ≤ L; linarith)
      ?_ ?_ hbd⟩
  · have hx : 1/L ≤ 1/10^6 := one_div_le_one_div_of_le (by norm_num) h₁
    have hy := pow_le_pow_left₀ hτ.le hp 3
    refine reps_mass ht hT hk hD (fun a => (he a).le) ?_
    change 2*(1/L) + 16*τ^3 ≤ 1/10^5
    linarith
  · have hv : 1 ≤ (r:ℝ) := by exact_mod_cast hr₀
    have hl' : 2*10^9*L ≤ B/20 := by
      have hu' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^6) h₁ 4
      have hh : L^5 ≤ B := le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by linarith : (1:ℝ) ≤ 10*r))
      linarith [mul_le_mul_of_nonneg_right hu' h₀.le]
    change 2*10^9*L ≤ D/20
    linarith
  rw [around,card_ball,← log_le_iff_le_exp
    (Nat.cast_pos.mpr (relationBall_card_bounds (undirected X) e _).1)]
  exact (growth_mono _ _ (by omega : 100*r ≤ 20000*r)).trans hg

theorem fixed_cover {τ : ℝ} (hτ : 0 < τ) (hs : τ ≤ 1/10^6) (N : ℕ) :
    ∃ u ≥ N, Scale u ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (∃ C : Cycle X, δ * (Nat.card V : ℝ) ≤ C.length) ∨
        exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) ∨ CoverScale X e u τ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (10^6))
  obtain ⟨u,hu,h,δ,hδ,hh⟩ := fixed_network hτ hs (max N m)
  have hl : 10^6 ≤ log u := (le_log_iff_exp_le (Nat.cast_pos.mpr h.pos)).mpr
    (hm.le.trans (by exact_mod_cast (le_max_right _ _).trans hu))
  refine ⟨u,by omega,h,δ,hδ,?_⟩
  intro V _ X e hn hc ht
  exact (hh V X e hn hc ht).imp_right
    (Or.imp_right (cover_scale hl h hτ hs ht))

end LinearCycles
end
