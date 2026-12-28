module

public import LinearCycles.EarlyKernel
public import LinearCycles.WalkAlternative
public import LinearCycles.LinearEntry

/-! The same walk has both an exponential bound on individual entries and the list estimate at a smaller absolute exponent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {H L b u : ℕ} {p : Plan} {ht : VertexTransitive X} {ξ : ℝ}

theorem Trial.chosen_diffuse (h : Trial ht e p α ε H C u L b)
    (sc : UniformScale α ε C B u) (hB : 0 < B) (hb : 0 < b)
    (hl : SpliceLists ht e p α ε H C u L b B
      (spliceExponent b C B) (spliceExponent b C B) ξ)
    {w : Edge X → ℝ} {idx : Candidate V u} (hw : w ∈ domain (Edge X))
    (hc : Chosen X len (lengthMass ht e p C u w) (mixture ht e p u B w) idx) :
    WalkScale X e (len idx) (actual ht e p C B w idx) (walkExponent b C B) ξ := by
  have s := h.retained hw hc.selected
  have hd := sc.dimensions _ s.live.1
  have hi := exponent_bounds C hb hB
  let γ := walkExponent b C B
  let δ := spliceExponent b C B
  have hg : γ ≤ δ*δ := min_le_left _ _
  have hm (x y) : mixture ht e p u B w idx x y ≤ (target γ (len idx))⁻¹ :=
    (s.trimmed_atom hd.short x y).trans (price_exponential s.pos (min_le_right _ _)
      (sc.atom _ (h.plan.wide.linear.2.trans s.scale.1)))
  refine hc.diffuse e (s.tail_st hd.tail) (one_le_pow₀ s.pos) s.range s.price (exp_pos _) s.volume
      ?_ (s.tail_span hd.tail) hm ?_
  · intro i hi a b hab
    have si := h.retained hw hi
    exact (si.trimmed_span (sc.dimensions _ si.live.1).smooth.fits a b hab).mono
      (Nat.mul_le_mul_right _ (hc.last i hi))
  intro i hret
  have si := h.retained hw hret
  by_cases hs : (len idx:ℝ)^δ ≤ len i
  · exact Or.inl (smaller_guess (hl w _ _ s si (hc.last i hret)).1 hs hi.1.le hg s.pos)
  have hx : (len idx:ℝ)^δ ≤ len idx :=
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast s.pos) hi.2).trans_eq (rpow_one _)
  exact Or.inr (smaller_guess ((hl w _ _ s s le_rfl).2 _ si (le_of_not_ge hs)) hx hi.1.le hg s.pos)

theorem Trial.both_walks (h : Trial ht e p α ε H C u L b)
    (sc : UniformScale α ε C B u) (hB : 0 < B) (hb : 0 < b)
    (hl : SpliceLists ht e p α ε H C u L b B
      (spliceExponent b C B) (spliceExponent b C B) ξ) :
    ∃ (R : ℕ) (K : Kernel V), u^40 ≤ 4*R ∧ growth X e 1 ≤ 6*R ∧
      (∀ a v, K a v ≤ exp (-(linearRate α C * R))) ∧
      SmoothWalk X e R K ∧ WalkScale X e R K (walkExponent b C B) ξ := by
  obtain ⟨w,hw,idx,hc⟩ := h.choose sc
  have s := h.retained hw hc.selected
  exact ⟨_,_,s.scale.1,s.degree,h.linear_atom sc hw hc,h.chosen_walk sc hw hc,
    h.chosen_diffuse sc hB hb hl hw hc⟩

end LinearCycles.Pieces
end
