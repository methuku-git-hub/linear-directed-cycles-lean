module

public import LinearCycles.ForcedLength
public import LinearCycles.SymmetricRoute

/-! One lazy orbit step followed by a uniform point of the closed forward
ball. The ball cap simultaneously controls large outdegree. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

abbrev Aut (X : Digraph V) := ↥(automorphismGroup X)

def pairLaw (ht : VertexTransitive X) (e : V) (r : ℕ) (q : Edge X → ℝ) : Law (V × V) :=
  if h : q ∈ domain (Edge X) then
    { mass := fun z => lazyStep X q e z.1 * uniformBall X e r z.1 z.2
      nonneg := fun z => mul_nonneg ((lazy_stochastic ht h).nonneg _ _)
        ((uniform_law ht r e).nonneg _ _)
      norm := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum,(uniform_law ht r e).row,mul_one]
        exact (lazy_stochastic ht h).row _ }
  else Law.point (e,e)

variable (ht : VertexTransitive X)

theorem pair_mass (hq : q ∈ domain (Edge X)) (e : V) (r : ℕ) (u v : V) :
    (pairLaw ht e r q).mass (u,v) = lazyStep X q e u * uniformBall X e r u v := by
  simp [pairLaw,hq]

theorem pair_continuous (e : V) (r : ℕ) (z : V × V) :
    ContinuousOn (fun q => (pairLaw ht e r q).mass z) (domain (Edge X)) := by
  have hc : Continuous (fun q => lazyStep X q e z.1 * uniformBall X e r z.1 z.2) := by
    unfold lazyStep mix follow
    fun_prop
  exact hc.continuousOn.congr (fun q hq => pair_mass ht hq e r z.1 z.2)

theorem pair_end (hq : q ∈ domain (Edge X)) (e : V) (r : ℕ) (v : V) :
    (pairLaw ht e r q).prob (fun z => z.2 = v) = conv (lazyStep X q) (uniformBall X e r) e v := by
  rw [Law.prob_sum,Fintype.sum_prod_type]
  simp [pair_mass ht hq,conv]

theorem pair_mid (hq : q ∈ domain (Edge X)) (e : V) (r : ℕ) (u : V) :
    (pairLaw ht e r q).prob (fun z => z.1 = u) = lazyStep X q e u := by
  rw [Law.prob_sum,Fintype.sum_prod_type]
  simp only [sum_ite_irrel,pair_mass ht hq,← Finset.mul_sum,(uniform_law ht r e).row,mul_one]
  simp

theorem pair_inv (g : Aut X) (hg : g • e = e) (r : ℕ) (q : Edge X → ℝ) (u v : V) :
    (pairLaw ht e r q).mass (g • u,g • v) = (pairLaw ht e r q).mass (u,v) := by
  by_cases hq : q ∈ domain (Edge X)
  · rw [pair_mass ht hq,pair_mass ht hq]
    let a : Automorphism X := ⟨g.val,g.property⟩
    have h₁ : lazyStep X q (g • e) (g • u) = lazyStep X q e u :=
      (lazy_stochastic ht hq).inv a _ _
    rw [hg] at h₁
    exact congrArg₂ (· * ·) h₁ ((uniform_law ht r e).inv a u v)
  have he (v : V) : e = g • v ↔ e = v := by
    conv_lhs => lhs; rw [← hg]
    exact g.val.injective.eq_iff
  simp [pairLaw,hq,Law.point,he]

end LinearCycles.Pieces
end
