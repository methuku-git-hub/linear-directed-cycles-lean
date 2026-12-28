module

public import LinearCycles.VariationalProduct
public import LinearCycles.TwoSided

/-! Smoothing via two moment inequalities for the original terminal law.
No completion of a reference law at impossible endpoints is required. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}

open Kernel Subdivision Cuts
variable {V : Type} [Fintype V] {X : Digraph V} {J : Kernel V}
  {w : Edge X → ℝ} {u i L : ℕ} {a b d η : ℝ}
  {P : Law A} {F : ℕ → A → Observation V} {U : A → ℝ} {Y : A → ℕ → ℝ}
  {M D : ℕ → Kernel V}

def ForwardTest (J : Kernel V) (u : ℕ) (f : ℕ → Observation V → ℝ) :=
  ∀ k < u, (∀ z, 0 ≤ f k z) ∧ ∀ x y, ∑ v, J x v * f k (x,v,y) ≤ 1

def ReverseTest (J : Kernel V) (u : ℕ) (f : ℕ → Observation V → ℝ) :=
  ∀ k < u, (∀ z, 0 ≤ f k z) ∧ ∀ v y, ∑ x, J x v * f k (x,v,y) ≤ 1

def ForwardBound (P : Law A) (F : ℕ → A → Observation V) (J : Kernel V) (u : ℕ)
    (U : A → ℝ) (a : ℝ) := ∀ f, ForwardTest J u f →
  P.mean (fun x => exp (-U x) * ∏ k ∈ range u, f k (F k x)) ≤ exp a

def ReverseBound (P : Law A) (F : ℕ → A → Observation V) (J : Kernel V) (u : ℕ)
    (b : ℝ) := ∀ f, ReverseTest J u f →
  P.mean (fun x => ∏ k ∈ range u, f k (F k x)) ≤ exp b

theorem two_tests [Nonempty V] (ht : VertexTransitive X) (hw : w ∈ domain (Edge X))
    (hd : 0 < d) (hM : ∀ k, Stochastic X (M k)) (hD : ∀ k, Stochastic X (D k))
    (hf : ForwardBound P F (lazyStep X w) u U a)
    (hr : ReverseBound P F (lazyStep X w) u b)
    (hm : ∀ k < u, Snapshot (push (weighted P Y L d i) (F k)) (lazyStep X w) (M k) (D k))
    (hp : 0 ≤ η) :
    η * (∑ k ∈ range u, average X w (M k)) ≤
      2 * (a+b + 2*log (1/wbar P Y L d i) + (weighted P Y L d i).mean U +
        u * (2*η^2)) := by
  let Q := weighted P Y L d i
  let T (k) := push Q (F k)
  have hj := lazy_stochastic ht hw
  let W (k) := first hj (hM k)
  let H (k) := second hj (hD k)
  have h₁ (k) (hk : k ∈ range u) : AC (T k).mass (W k).mass :=
    (hm k (mem_range.mp hk)).forward hj (hM k)
  have h₂ (k) (hk : k ∈ range u) : AC (T k).mass (H k).mass :=
    (hm k (mem_range.mp hk)).backward hj (hD k)
  have ht' := hf (fun k z => (T k).mass z / (W k).mass z) (fun k hk =>
    ⟨fun _ => div_nonneg (Law.nonneg _ _) (Law.nonneg _ _),(hm k hk).fwd hj (hM k)⟩)
  have hr' := hr (fun k z => (T k).mass z / (H k).mass z) (fun k hk =>
    ⟨fun _ => div_nonneg (Law.nonneg _ _) (Law.nonneg _ _),(hm k hk).rev hj (hD k)⟩)
  have hf' := test_weighted (P := P) (Y := Y) (L := L) (i := i) (F := F) (M := W)
    (a := a) (U := U) hd h₁ ht'
  have hb' := test_weighted (P := P) (Y := Y) (L := L) (i := i) (F := F) (M := H)
    (a := b) (U := fun _ => 0) hd h₂ (by simpa only [neg_zero,exp_zero,one_mul,ratio,T,Q] using hr')
  have hs := sum_le_sum (s := range u) fun k hk =>
    smooth_divergence ht hw (hM k) (hD k) (T k) (h₁ k hk) (h₂ k hk) hp
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul] at hs
  dsimp only at hf' hb'
  rw [Law.mean_const] at hb'
  exact hs.trans (by unfold W at hf'; unfold H at hb'; unfold T Q; linarith)

end LinearCycles.Info
end
