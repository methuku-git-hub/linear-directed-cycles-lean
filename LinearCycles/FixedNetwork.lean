module

public import LinearCycles.FixedCenters
public import LinearCycles.CutWeight

/-! The weighted graph arising in the fixed-scale alternative, before
two-color sampling. Its positive arcs have short directed realizations. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real
open scoped Classical

structure Network {V : Type} [Fintype V] (X : Digraph V) (r : ℕ) (τ B : ℝ)
    (Z : Finset V) (W : Kernel V) : Prop where
  nonneg : ∀ i j, 0 ≤ W i j
  localArc : Span X (6*r) W
  balance : ∀ i, (∑ j ∈ Z, W i j) = ∑ j ∈ Z, W j i
  degrees : ∀ i, (1-4*τ)*B ≤ (∑ j ∈ Z, W i j) ∧ (∑ j ∈ Z, W i j) ≤ (1+4*τ)*B
  total : (1-2*τ) * Nat.card V ≤ (∑ i ∈ Z, ∑ j ∈ Z, W i j) ∧
    (∑ i ∈ Z, ∑ j ∈ Z, W i j) ≤ Nat.card V
  cuts : ∀ S ⊆ Z, S.Nonempty → (Z \ S).Nonempty → B/1000 ≤ Kernel.cost S Z W

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

theorem network (hc : Connected X) (ht : VertexTransitive X)
    (c : Centers K D τ B T R X Z) (h : Prune.Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4)
    {r : ℕ} (hg : Span X r K)
    {ξ : ℝ} (hd : B ≤ D) (he : ∀ a, badMiddle K D a ≤ ξ)
    (hx : 2*ξ + 16*τ^3 ≤ 1/10^5) (e : V) :
    Network X r τ B Z (arcWeight T Z e) := by
  have hs' : τ ≤ 1/4 := by linarith
  have heq := exact_balance ht c h hb hp hs' e
  refine ⟨weight_nonnegative h hs' e,arc_span c h hk hb hp hs hg e,
    fun i => (heq i).1.trans (heq i).2.symm,?_,?_,?_⟩
  · intro i
    rw [(heq i).1]
    exact volume_bound ht hk c h hb hp hs' i
  · simp_rw [fun i => (heq i).1]
    rw [total_volume ht c h hb (by nlinarith) e,Nat.card_eq_fintype_card,mul_comm (1-2*τ)]
    exact ⟨mul_le_mul_of_nonneg_left (h.mass e) (by positivity),
      mul_le_of_le_one_right (by positivity) (mass_le_one (Q_stochastic hk) h e)⟩
  intro S hS hi hj
  simpa only [min_eq_left hd] using cut_weight hc ht c h hk hb hp hs hvar
    (hb.trans_le hd) he hx e hS hi hj

def NetworkScale (X : Digraph V) (e : V) (u : ℕ) (τ : ℝ) :=
  ∃ r : ℕ, u^12 ≤ r ∧ r < u^60 ∧
    let K := uniformBall X e r
    let L := budget X e u r
    let D := (10*r : ℝ)^2 * L^10
    let B := (10*r : ℝ)^2 * L^5
    20000 * log u ≤ L ∧ growth (undirected X) e (20000*r) ≤ L ∧
    Stochastic X K ∧ Span X r K ∧
    (∀ a b, X a b → variation (two K) a b ≤ 1/10^4) ∧
    (∀ a b, K a b < D⁻¹) ∧ (∀ a, badMiddle K D a < 1/L) ∧
    ∃ T R Z, Prune.Pruned X (Q K) τ T R ∧ Centers K D τ B T R X Z ∧
      Network X r τ B Z (arcWeight T Z e)

theorem network_of_sample {e : V} {u : ℕ} (hu : 10^6 ≤ log u) (hs : Scale u)
    (hτ : 0 < τ) (hp : τ ≤ 1/10^6) (hc : Connected X) (ht : VertexTransitive X)
    (h : SampledScale X e u τ) : NetworkScale X e u τ := by
  obtain ⟨r,hr,hr',hl,hg,hk,hsp,hd,hm,he,T,R,Z,hT,hZ⟩ := h
  let L := budget X e u r
  have h₁ : 10^6 ≤ L := by unfold L; linarith
  have h₂ : 1 ≤ L := by linarith
  have hr₀ := hs.pos.trans_le ((hs.self_le 12 (by decide)).trans hr)
  refine ⟨r,hr,hr',hl,hg,hk,hsp,hd,hm,he,T,R,Z,hT,hZ,?_⟩
  have h₀ : 0 < (10*r : ℝ)^2 * L^5 := by
    have : 0 < L := by linarith
    positivity
  refine network hc ht hZ hT hk h₀ hτ hp hd hsp ?_ (fun a => (he a).le) ?_ e
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ (by decide : 5 ≤ 10)) (by positivity)
  have h₃ : 1/L ≤ 1/10^6 := one_div_le_one_div_of_le (by norm_num) h₁
  have h₄ := pow_le_pow_left₀ hτ.le hp 3
  change 2*(1/L) + 16*τ^3 ≤ 1/10^5
  linarith

theorem fixed_network {τ : ℝ} (hτ : 0 < τ) (hs : τ ≤ 1/10^6) (N : ℕ) :
    ∃ u ≥ N, Scale u ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (∃ C : Cycle X, δ * (Nat.card V : ℝ) ≤ C.length) ∨
        exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) ∨ NetworkScale X e u τ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (10^6))
  obtain ⟨u,hu,h,δ,hδ,hh⟩ := fixed_centers hτ (by linarith) (max N m)
  have hl : 10^6 ≤ log u := (le_log_iff_exp_le (Nat.cast_pos.mpr h.pos)).mpr
    (hm.le.trans (by exact_mod_cast (le_max_right _ _).trans hu))
  refine ⟨u,by omega,h,δ,hδ,?_⟩
  intro V _ X e hn hc ht
  exact (hh V X e hn hc ht).imp_right
    (Or.imp_right (network_of_sample hl h hτ hs hc ht))

end LinearCycles
end
