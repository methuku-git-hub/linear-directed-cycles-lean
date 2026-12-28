module

public import LinearCycles.RawPair

/-! The two-slot kernel from a uniform translate. Both ordered marginals
are uniform by transitivity, even if the two positions agree. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Tests
variable {F Y : T → V} {P : Law T}

def stationary (X : Digraph V) (P : Law T) (F Y : T → V) (a b : V) :=
  Fintype.card V * (flat (Aut X)).mean fun g =>
    P.prob fun z => g • F z = a ∧ g • Y z = b

theorem stationary_sym (X : Digraph V) (P : Law T) (F Y : T → V) :
    Sym X (stationary X P F Y) := by
  intro a u v
  let g : Aut X := ⟨a.toEquiv,a.map_arc⟩
  change stationary X P F Y (g • u) (g • v) = _
  unfold stationary Law.mean
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  have he (x y : V) : g • x = g • y ↔ x = y := g.val.injective.eq_iff
  simp only [Equiv.coe_mulLeft,mul_smul,he,flat]

theorem stationary_row (ht : VertexTransitive X) (P : Law T) (F Y : T → V) (a : V) :
    ∑ b, stationary X P F Y a b = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)).ne'
  have he : (∑ v, ∑ b, stationary X P F Y v b) = Fintype.card V := by
    have hp (g : Aut X) (z : T) : (∑ u, ∑ w, if g • F z = u ∧ g • Y z = w then (1:ℝ) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun u w => if g • F z = u ∧ g • Y z = w then (1:ℝ) else 0)]
      simpa only [Prod.mk.injEq,Prod.mk.eta,Prod.ext_iff] using
        (show (∑ z' : V × V, if (g • F z,g • Y z) = z' then (1:ℝ) else 0) = 1 by simp)
    unfold stationary
    simp only [← Finset.mul_sum]
    have hs (g : Aut X) : (∑ u, ∑ w, P.prob fun z => g • F z = u ∧ g • Y z = w) = 1 := by
      unfold Law.prob
      simp_rw [← Law.sum]
      refine (P.congr (g := fun _ => 1) ?_).trans (P.mean_const _)
      intro z _
      refine Eq.trans ?_ (hp g z)
      exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by
        by_cases hh : g • F z = u ∧ g • Y z = w <;> simp [hh]
    simp_rw [← Law.sum,hs,Law.mean_const,mul_one]
  apply mul_left_cancel₀ hn
  rw [mul_one]
  have hu (v : V) : ∑ b, stationary X P F Y v b = ∑ b, stationary X P F Y a b :=
    (stationary_sym X P F Y).rows ht v a
  rw [sum_congr rfl (fun v _ => hu v),sum_const,card_univ,nsmul_eq_mul] at he
  exact he

theorem stationary_st (ht : VertexTransitive X) (P : Law T) (F Y : T → V) :
    Stochastic X (stationary X P F Y) := by
  have h := stationary_sym X P F Y
  exact ⟨fun _ _ => mul_nonneg (Nat.cast_nonneg _) ((flat (Aut X)).ge_zero
      fun _ => (P.prob_range _).1), stationary_row ht P F Y,
    fun b => (h.balance ht b b).symm.trans (stationary_row ht P F Y b),h⟩

theorem stationary_continuous {W : Type} [TopologicalSpace W] {s : Set W}
    {Q : W → Law T} (h : ∀ z, ContinuousOn (fun w => (Q w).mass z) s)
    (X : Digraph V) (F Y : T → V) (a b : V) :
    ContinuousOn (fun w => stationary X (Q w) F Y a b) s := by
  simp only [stationary,Law.prob,Law.mean]
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun g _ =>
    continuousOn_const.mul (continuousOn_finsetSum _ fun z _ =>
      (h z).mul continuousOn_const))

theorem stationary_support {a b : V} (h : stationary X P F Y a b ≠ 0) :
    ∃ (g : Aut X) (z : T), P.mass z ≠ 0 ∧ g • F z = a ∧ g • Y z = b := by
  obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have he := right_ne_zero_of_mul hg
  dsimp only at he
  rw [Law.prob_sum] at he
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero he
  split at hz
  next hv => exact ⟨g,z,hz,hv⟩
  exact False.elim (hz rfl)

end LinearCycles.Pieces
end
