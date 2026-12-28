module

public import LinearCycles.EarlyBill
public import LinearCycles.WalkAlternative

/-! Choose the tolerated early loss after the exponent parameters but before the tag threshold and the starting ball scale. -/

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

theorem choose_early (C B : ℕ) (ha : 0 < α) (ha' : α ≤ 1) (hx : 0 < ξ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10^24 ∧ earlyCost α ε C B ≤ ξ/4 := by
  let c := 4*localFactor C B + tailFactor C B (crossHalf α C B)/12
  have hc : 0 < c := by
    unfold c
    linarith [factor_big C B,tailFactor_nonneg C B (crossHalf_bounds C B ha ha').1.le]
  let ε := min (1/10^24) (ξ/4/c)
  refine ⟨ε,lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  have he : ε*c ≤ ξ/4 := (le_div_iff₀ hc).mp (min_le_right _ _)
  unfold earlyCost
  exact le_trans (le_of_eq (by unfold c; ring : _ = ε*c)) he

theorem diffuse_parameters (hc : 3 ≤ C) (hB : 101 ≤ B) (hb : 20 ≤ b)
    (ha : 0 < α) (ha' : α ≤ 1/10^24) (hx : 0 < ξ) :
    ∃ ε : ℝ, ∃ H N : ℕ, earlyCost α ε C B ≤ ξ/4 ∧
      ∀ u ≥ N, UniformScale α ε C B u ∧ Wide (crossHalf α C B) ε u ∧
        (∀ R, shortEnd u < R → SeamScale H C b B R ξ) ∧
        ∀ n L, ∃ p, Calibrated p α ε H C u n L b := by
  obtain ⟨ε,he,he',hv⟩ := choose_early C B ha (by linarith) hx
  obtain ⟨H,M,hM⟩ := smooth_parameters hc hB ha ha' he he'
  have hh := crossHalf_bounds C B ha (by linarith : α ≤ 1)
  obtain ⟨U,hU⟩ := wide_exists hh.1 hh.2 he (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (seam_uniform H C (by omega : 0 < b) (by omega : 0 < B) hx)
  refine ⟨ε,H,max M (max U N),hv,?_⟩
  intro u hu
  obtain ⟨hs,hp⟩ := hM u (by omega)
  exact ⟨hs,hU u (by omega),hN u (by omega),hp b hb⟩

end LinearCycles.Pieces
end
