module

public import LinearCycles.StepProduct

/-! Project raw words to the two kernel steps. The accumulated product
is computed exactly, allowing an arbitrary test of the final vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info
variable {ht : VertexTransitive X} {x y : List (Letter X T)} {i k m n : ℕ}
    {f : ℕ → Observation V → ℝ} {P : Law T}

theorem avg_nil {A : Type} [Fintype A] (Q : Law A) (F : List A → ℝ) : avg Q 0 F = F [] := by
  rw [← avg_const Q 0 (F [])]
  exact avg_congr _ fun x hx => by rw [List.length_eq_zero_iff.mp hx]

variable (ht : VertexTransitive X) (e : V) (r : ℕ) (P : Law T) (hq : q ∈ domain (Edge X))
include hq

theorem project_draw (g : Aut X) (F H : V → ℝ) :
    (draw ht e r q P).mean (fun a => F (g • a.1.1.1) * H (g • a.1.1.2)) =
      ∑ v, lazyStep X q (g • e) v * F v * ∑ y, uniformBall X e r v y * H y := by
  unfold draw
  rw [first_avg _ P (fun z : (V × V) × Aut X => F (g • z.1.1) * H (g • z.1.2)),
    first_avg _ _ (fun z : V × V => F (g • z.1) * H (g • z.2)),Law.mean,Fintype.sum_prod_type]
  have he (u v) : lazyStep X q (g • u) (g • v) = lazyStep X q u v :=
    (lazy_stochastic ht hq).inv ⟨g.val,g.property⟩ u v
  have hh (u v) : uniformBall X e r (g • u) (g • v) = uniformBall X e r u v :=
    (uniform_law ht r e).inv ⟨g.val,g.property⟩ u v
  refine Fintype.sum_equiv g.val _ _ fun u => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv g.val _ _ fun v => ?_
  change (pairLaw ht e r q).mass (u,v) * (F (g • u) * H (g • v)) =
    lazyStep X q (g • e) (g • u) * F (g • u) * (uniformBall X e r (g • u) (g • v) * H (g • v))
  rw [pair_mass ht hq,he,hh]; ring

theorem raw_product (g : Aut X) (z : V) (H : V → ℝ) (n : ℕ) (f : ℕ → Observation V → ℝ) :
    avg (draw ht e r q P) n
      (fun x => productAt ht e g z f 0 n x * H (g • endpoint ht e x)) =
      Info.propagate (lazyStep X q) (uniformBall X e r) z H n f (g • e) := by
  let Q := draw ht e r q P
  let J := lazyStep X q
  let B := uniformBall X e r
  induction n generalizing f g with
  | zero =>
    rw [avg_nil]
    simp [productAt,Info.propagate,endpoint,frame]
  | succ n ih =>
    let G := Info.propagate J B z H n (following f)
    let F := fun v => f 0 (g • e,v,z)
    refine Eq.trans ?_ (project_draw ht e r P hq g F G)
    have he (a : Letter X T) :
        avg Q n (fun x => productAt ht e g z f 0 (n+1) (a::x) * H (g • endpoint ht e (a::x))) =
          F (g • a.1.1.1) * G (g • a.1.1.2) := by
      have hm := ih (g*step ht e a) (following f)
      rw [mul_smul,step_root] at hm
      unfold F G J B
      rw [← hm,← avg_scale]
      apply avg_congr
      intro x hx
      rw [product_cons,mul_assoc,endpoint,frame_cons,mul_smul,mul_smul]
      rfl
    let φ := fun x : List (Letter X T) =>
      productAt ht e g z f 0 (n+1) x * H (g • endpoint ht e x)
    have hs : avg Q (n+1) φ = Q.mean (fun a => avg Q n (fun x => φ (a::x))) := by
      rw [show n+1=1+n by omega,avg_append,singleton_avg]
      rfl
    exact hs.trans (Q.congr fun a _ => he a)

end LinearCycles.Pieces
end
