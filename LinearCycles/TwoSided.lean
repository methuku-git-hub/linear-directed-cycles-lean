module

public import LinearCycles.StepRatios

/-! Smooth rows in terms of two whole-trajectory divergence costs.
The reference laws need only have the specified lazy steps in the
appropriate direction. The observed process need not be Markov. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}
open Kernel Subdivision
variable {V : Type} [Fintype V] [Nonempty V] {X : Digraph V}
  {J K L : Kernel V} {w : Edge X → ℝ}

variable {I : Type} [LinearOrder I] {S : Finset I}
  {P Q R : Law A} {F : I → A → Observation V} {U D : I → Kernel V}

def Forward (Q : Law A) (J : Kernel V) (S : Finset I) (F : I → A → Observation V) :=
  Transition Q S F (fun t b => J t.1 b) (fun t b => (t.1,b,t.2.2))

def Backward (R : Law A) (J : Kernel V) (S : Finset I) (F : I → A → Observation V) :=
  Transition (I := Iᵒᵈ) R S F (fun t a => J a t.2.1) (fun t a => (a,t.2.1,t.2.2))

theorem two_sided (ht : VertexTransitive X) (hw : w ∈ domain (Edge X))
    (hu : ∀ i, Stochastic X (U i)) (hd : ∀ i, Stochastic X (D i))
    (hf : Forward Q (lazyStep X w) S F) (hr : Backward R (lazyStep X w) S F)
    (hq : AC P.mass Q.mass) (ha : AC P.mass R.mass)
    (hm : ∀ i ∈ S, Snapshot (push P (F i)) (lazyStep X w) (U i) (D i))
    {η : ℝ} (hp : 0 ≤ η) :
    η * (∑ i ∈ S, average X w (U i)) ≤
      2 * (cost P.mass Q.mass + cost P.mass R.mass + S.card * (2*η^2)) := by
  have hj := lazy_stochastic ht hw
  let W (i : I) := first hj (hu i)
  let Y (i : I) := second hj (hd i)
  have h₁ (i) (hi : i ∈ S) : AC (push P (F i)).mass (W i).mass :=
    (hm i hi).forward hj (hu i)
  have h₂ (i) (hi : i ∈ S) : AC (push P (F i)).mass (Y i).mass :=
    (hm i hi).backward hj (hd i)
  have hq' := chain_cost (P := P) (Q := Q) (R := W) hq hf h₁
    (fun i hi t => (hm i hi).fwd hj (hu i) t.1 t.2.2)
  have ha' := chain_cost (I := Iᵒᵈ) (P := P) (Q := R) (R := Y) ha hr h₂
    (fun i hi t => (hm i hi).rev hj (hd i) t.2.1 t.2.2)
  have hs := sum_le_sum (s := S) fun i hi =>
    smooth_divergence ht hw (hu i) (hd i) (push P (F i)) (h₁ i hi) (h₂ i hi) hp
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,
    nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add hq' ha') _) (by norm_num))

end LinearCycles.Info
end
