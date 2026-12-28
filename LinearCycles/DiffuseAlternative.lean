module

public import LinearCycles.DiffuseWalk
public import LinearCycles.DiffuseParameters

/-! The common-kernel conclusion with no list, spacing, geometric, or choice hypothesis. Its exponent is fixed before any error tolerance. The scale can be forced beyond any prescribed threshold. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {H L b d z m : ℕ} {p : Plan}
variable {u : ℕ} {ξ : ℝ}

theorem diffuse_large_ball :
    ∃ γ c : ℝ, 0 < γ ∧ 0 < c ∧ ∀ ξ : ℝ, 0 < ξ → ∃ N : ℕ, ∀ u ≥ N,
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V), VertexTransitive X →
      exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) →
      ∃ (R : ℕ) (K : Kernel V), u^40 ≤ 4*R ∧ growth X e 1 ≤ 6*R ∧
        (∀ a v, K a v ≤ exp (-(c * R))) ∧ SmoothWalk X e R K ∧ WalkScale X e R K γ ξ := by
  let C : ℕ := 10^6
  let B : ℕ := 10^8
  let b : ℕ := 10^30
  have hC : 3 ≤ C := by norm_num [C]
  have hB : 101 ≤ B := by norm_num [B]
  have hb : 20 ≤ b := by norm_num [b]
  have he : 21*localDegree C B ≤ b := by norm_num [localDegree,C,B,b]
  have hp : 0 < B := by omega
  have hq : 0 < b := by omega
  refine ⟨walkExponent b C B,linearRate (1/10^100) C,walkExponent_pos C hq hp,
    linearRate_pos C (by norm_num),?_⟩
  intro ξ hx
  obtain ⟨ε,H,N,hc,hN⟩ := diffuse_parameters hC hB hb (by norm_num : (0:ℝ) < 1/10^100)
    (by norm_num) hx
  refine ⟨N,?_⟩
  intro u hu V _ X e ht h
  obtain ⟨sc,hv,ss,hs⟩ := hN u hu
  obtain ⟨p,hp'⟩ := hs (Fintype.card V) (Pieces.limit V)
  have ha := early_estimates ht e p H (Pieces.limit V) sc hp he hv hc
  exact Trial.both_walks ⟨hp',h⟩ sc hp hq (ha.lists hp hq sc ss)

theorem diffuse_alternative :
    ∃ γ c : ℝ, 0 < γ ∧ 0 < c ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/10^64 →
      ∃ N : ℕ, ∀ u ≥ N, ∀ M : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
        2 ≤ Nat.card V → Connected X → VertexTransitive X →
        (∃ c : Cycle X, δ * (Nat.card V : ℝ) ≤ c.length) ∨
          ∃ (R : ℕ) (K : Kernel V), M < R ∧ u^40 ≤ 4*R ∧ c*R ≤ log (Nat.card V) ∧
            growth X e 1 ≤ 6*R ∧ (∀ a v, K a v ≤ exp (-(c * R))) ∧
            SmoothWalk X e R K ∧ WalkScale X e R K γ ξ := by
  obtain ⟨γ,c,hγ,hc',hg⟩ := diffuse_large_ball
  refine ⟨γ,c,hγ,hc',?_⟩
  intro ξ hx hx'
  obtain ⟨N,hN⟩ := hg ξ hx
  obtain ⟨L,hL⟩ := unbounded_scales hγ
  refine ⟨max N L,?_⟩
  intro u hu M
  obtain ⟨δ,hδ,h⟩ := hL u (by omega) M
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hc ht
  rcases h V X e hn hc ht with hh|⟨hh,hs⟩
  · exact Or.inl hh
  obtain ⟨R,K,hR,hd,hm,h₁,h₂⟩ := hN u (by omega) V X e ht hh
  have ht' := sum_le_sum (s := univ) fun v _ => hm e v
  rw [h₁.law.row,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,exp_neg,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at ht'
  have hl := (le_log_iff_exp_le ((exp_pos _).trans_le ht')).mpr ht'
  exact Or.inr ⟨R,K,hs R K ξ hR hx.le hx' h₂,hR,hl,hd,hm,h₁,h₂⟩

end LinearCycles.Pieces
end
