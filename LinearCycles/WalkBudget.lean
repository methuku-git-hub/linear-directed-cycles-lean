module

public import LinearCycles.PlanBounds

/-! The three summed estimates for actual raw letters, followed by the
finite splitting theorem for every length with nonzero survival. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real
variable {p : Plan} {α ε : ℝ} {H m C : ℕ}
variable (ht : VertexTransitive X) (e : V) (q : Edge X → ℝ)

def allowance (ht : VertexTransitive X) (e : V) (p : Plan) (q : Edge X → ℝ) (α : ℝ) :=
  (model ht e p q).rate α p.cutoff (Fintype.card (Pair p.radius)) p.sizes (mark (p := p))

theorem label_tail (p : Plan) (i : ℕ) :
    (model ht e p q).law.prob (large (mark (p := p)) i) = p.tags.prob (large sizeOfMark i) :=
  second_avg _ p.tags (fun j => if large sizeOfMark i j then 1 else 0)

variable (h : Bounds p α ε H m C)
include h

theorem allowance_sum (N : ℕ) :
    4 * ∑ l ∈ Icc 2 N, (l:ℝ)*(allowance ht e p q α l + late m (hazardScale C) l) ≤ ε := by
  have he : Fintype.card (Pair p.radius) = (p.radius+3)^2 := by
    simp [Pair,pow_two]
  have hu (j : ℕ) : tag_price p.sizes (mark (p := p)) (model ht e p q).law j =
      tag_price p.sizes sizeOfMark p.tags j := by
    unfold tag_price
    simp only [label_tail]
  simp only [allowance,rate,he,hu,mul_add,sum_add_distrib]
  rw [← mul_add,← mul_add]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (dyadic_budget p.prob h.dyadic h.exp N H h.start h.minimum)
      (geometric_sum h.alpha p.cutoff ((p.radius+3)^2) N))
    (late_sum N h.scale h.hazard)) (show (0:ℝ) ≤ 4 by norm_num)) h.total

theorem prepared (N : ℕ) (hq : q ∈ domain (Edge X))
    (hc : 2*((ball X p.radius e).card:ℝ)⁻¹ ≤ exp (-(2*m+1:ℝ))) :
    (model ht e p q).Ready X e ε ((ball X p.radius e).card:ℝ)⁻¹ N m
      (allowance ht e p q α) (hazardScale C) := by
  let D := model ht e p q
  let ρ := ((ball X p.radius e).card:ℝ)⁻¹
  have hp : 0 ≤ ρ := by unfold ρ; positivity
  have hm : D.RawCap ρ := cap ht e q p hq
  have hs (i : ℕ) (_ : 0 < i) (hi : i ≤ m) : 2*ρ ≤ exp (-(D.score i + 1)) := by
    refine hc.trans (exp_le_exp.mpr ?_)
    change -(2*(m:ℝ)+1) ≤ -(p.score i+1)
    linarith [h.upper i,show (i:ℝ) ≤ m by exact_mod_cast hi]
  have hl := layout ht e q h
  have hu (x) : D.early x = spacing p.sizes (mark (p := p)) x *
      gapTest (metricEdges ht e p.radius p.horizon p.tags q) p.beta p.cutoff (first e p.radius)
        (last ht e p.radius) x := rfl
  have h₁ : ∀ x, x.length = 1 → D.test x = 1 :=
    test_one (fun x hx => hl.single hu hx) hm (label_tax ht e q p)
      (by linarith [hs 1 (by decide) h.scale])
  have hb := hl.budget hu ht (tag_data ht e q h) h₁ (late_nonneg m C)
    h.eps h.small (allowance_sum ht e q h N)
  refine ⟨hb,hl.frames,hm,hp,label_tax ht e q p,hs,h.scale,?_⟩
  intro i
  have hi : (1:ℝ) ≤ ((i+1 : ℕ):ℝ) := by exact_mod_cast (Nat.le_add_left 1 i)
  exact ⟨by unfold hazardScale; positivity,by
    unfold hazardScale
    exact (one_div_le_one_div_of_le one_pos (one_le_pow₀ hi)).trans (by norm_num)⟩

end LinearCycles.Pieces
end
