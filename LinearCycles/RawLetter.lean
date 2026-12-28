module

public import LinearCycles.RawPair

/-! A raw letter contains the two sampled vertices, a uniform frame for
choosing a path equivariantly, and a separate independent tag. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable {A B : Type} [Fintype A] [Fintype B]

def tensor (P : Law A) (Q : Law B) : Law (A × B) where
  mass x := P.mass x.1 * Q.mass x.2
  nonneg x := mul_nonneg (P.nonneg _) (Q.nonneg _)
  norm := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,Q.norm,mul_one]
    exact P.norm

theorem first_avg (P : Law A) (Q : Law B) (f : A → ℝ) :
    (tensor P Q).mean (fun x => f x.1) = P.mean f := by
  rw [Law.mean,Fintype.sum_prod_type]
  simp only [tensor,← Finset.sum_mul,← Finset.mul_sum,Q.norm,mul_one,Law.mean]

theorem second_avg (P : Law A) (Q : Law B) (f : B → ℝ) :
    (tensor P Q).mean (fun x => f x.2) = Q.mean f := by
  rw [Law.mean,Fintype.sum_prod_type,sum_comm]
  simp only [tensor,← Finset.sum_mul,P.norm,one_mul,Law.mean]

abbrev Letter (X : Digraph V) (T : Type) := ((V × V) × Aut X) × T

def draw (ht : VertexTransitive X) (e : V) (r : ℕ) (q : Edge X → ℝ) (P : Law T) :=
  tensor (tensor (pairLaw ht e r q) (Tests.flat (Aut X))) P

def rotate (g : Aut X) : Equiv.Perm (Letter X T) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.prodCongr g.val g.val) (Equiv.mulLeft g)) (Equiv.refl _)

variable (ht : VertexTransitive X)

theorem draw_inv (g : Aut X) (hg : g • e = e) (r : ℕ) (q : Edge X → ℝ)
    (P : Law T) (a : Letter X T) :
    (draw ht e r q P).mass (rotate g a) = (draw ht e r q P).mass a := by
  change (pairLaw ht e r q).mass (g • a.1.1.1,g • a.1.1.2) * _ * _ = _
  rw [pair_inv ht g hg]
  rfl

theorem draw_cap (hq : q ∈ domain (Edge X)) (e : V) (r : ℕ) (P : Law T) (v : V) :
    (draw ht e r q P).prob (fun a => a.1.1.2 = v) ≤ ((ball X r e).card:ℝ)⁻¹ := by
  have hh : (draw ht e r q P).prob (fun a => a.1.1.2 = v) =
      (pairLaw ht e r q).prob (fun z => z.2 = v) := by
    unfold Law.prob draw
    exact (first_avg _ P (fun x : (V × V) × Aut X => if x.1.2 = v then 1 else 0)).trans
      (first_avg (pairLaw ht e r q) (Tests.flat (Aut X)) (fun x : V × V => if x.2 = v then 1 else 0))
  rw [hh,pair_end ht hq]
  exact conv_max (lazy_stochastic ht hq) (uniform_bound X e r) _ _

theorem draw_continuous (e : V) (r : ℕ) (P : Law T) (a : Letter X T) :
    ContinuousOn (fun q => (draw ht e r q P).mass a) (domain (Edge X)) :=
  ((pair_continuous ht e r a.1.1).mul continuousOn_const).mul continuousOn_const

theorem supported (hq : q ∈ domain (Edge X)) {P : Law T} {a : Letter X T}
    (h : (draw ht e r q P).mass a ≠ 0) :
    (e = a.1.1.1 ∨ X e a.1.1.1) ∧ ReachWithin X r a.1.1.1 a.1.1.2 := by
  have h₀ : (pairLaw ht e r q).mass (a.1.1.1,a.1.1.2) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul h)
  rw [pair_mass ht hq] at h₀
  refine ⟨lazy_arc _ _ _ (left_ne_zero_of_mul h₀),?_⟩
  have h₁ := right_ne_zero_of_mul h₀
  by_contra he
  exact h₁ (by simp [uniformBall,relationBall_iff_reachWithin,he])

end LinearCycles.Pieces
end
