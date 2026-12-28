module

public import LinearCycles.UniformScale

/-! Properties of the concrete transition proved before the middle-vertex list argument. The row estimate is for a single application. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}

structure SmoothWalk (X : Digraph V) (e : V) (R : ℕ) (K : Kernel V) : Prop where
  large : 10^5 < R
  law : Stochastic X K
  span : Span X (R^4) K
  volume : growth (undirected X) e (100*R^4) ≤ (R:ℝ)^7
  smooth : ∀ a b, X a b → variation K a b ≤ 1/10^4
  atom : ∀ a b, K a b ≤ (exp (√(R:ℝ)))⁻¹

theorem SmoothWalk.log_order (h : SmoothWalk X e R K) :
    (R:ℝ) ≤ (log (Nat.card V))^2 := by
  have hl := sum_le_sum (s := univ) fun b _ => h.atom e b
  rw [h.law.row,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hl
  have hh := (le_log_iff_exp_le ((exp_pos _).trans_le hl)).mpr hl
  exact (sq_sqrt (Nat.cast_nonneg R)).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) hh _)

theorem SmoothWalk.entry (h : SmoothWalk X e R K) (hg : γ ≤ 1/2) (v y : V) :
    K v y ≤ (target γ R)⁻¹ := by
  have hr := h.large
  have hn : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  refine (h.atom _ _).trans ?_
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [sqrt_eq_rpow,exp_le_exp]
  exact rpow_le_rpow_of_exponent_le hn hg

theorem SmoothWalk.with_middle (h : SmoothWalk X e R K) (hg : γ ≤ 1/2)
    (hm : ∀ a, badMiddle K (target γ R) a ≤ ξ) : WalkScale X e R K γ ξ := by
  have hr := h.large
  have hn : 100 ≤ (R:ℝ) := by exact_mod_cast (show 100 ≤ R by omega)
  exact ⟨one_le_pow₀ (by omega),hn.trans (le_self_pow₀ (by linarith) (by decide)),exp_pos _,
    h.law,h.span,h.volume,fun a b he => (contract h.law a b).trans (h.smooth a b he),
    h.entry hg,hm⟩

variable {F : Candidate V u → Kernel V} {idx : Candidate V u} {μ : Candidate V u → ℝ}
    {E : Kernel V}

theorem smooth_product (s : Selected ht e p α ε H C u L b w (len idx))
    (h : Chosen X len μ F idx) (he : Stochastic X E) (hs : Span X (walkRange p (len idx)) E)
    (hf : ∀ i, Retain μ len i → Span X (walkRange p (len idx)) (F i))
    (hm : ∀ v y, F idx v y ≤ (exp (√(len idx:ℝ)))⁻¹) :
    SmoothWalk X e (len idx) (productLaw len μ F idx E) := by
  let A (i : Subtype (Retain μ len)) := F i.val
  have hA (i) : Stochastic X (A i) := h.law _
  have hw (i) : 0 ≤ normalize (Retain μ len) μ i :=
    div_nonneg (h.nonneg _) h.mass_pos.le
  have hh := blend_stochastic hw (normalize_sum h.mass_pos) hA
  have ha := h.law idx
  refine ⟨s.scale.2,conv_stochastic (conv_stochastic hh ha) he,?_,s.volume,?_,
    max_step he (conv_max hh hm)⟩
  · have hb := blend_span (normalize (Retain μ len) μ) (F := A) (fun i => hf i.val i.property)
    intro v y hv
    exact ((((hb.comp (hf idx h.selected)).comp hs) v y hv)).mono s.range
  intro v y hv
  exact (variation_comp he _ _ _).trans ((variation_comp ha _ _ _).trans (h.smooth v y hv))

end LinearCycles.Pieces
end
