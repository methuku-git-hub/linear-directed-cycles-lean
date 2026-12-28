module

public import LinearCycles.RawPropagation
public import LinearCycles.PairOrbit

/-! Each forward product has expectation at most one from every root.
In reverse, average the initial frame and allow a test of the final vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info
variable {ht : VertexTransitive X} {x y : List (Letter X T)} {i k m n : ℕ}
    {f : ℕ → Observation V → ℝ} {P : Law T}
open Tests

theorem flat_sum (ht : VertexTransitive X) (e : V) (H : V → ℝ) :
    Fintype.card V * (flat (Aut X)).mean (fun g => H (g • e)) = ∑ v, H v := by
  let P := flat (Aut X)
  have he (v) : (push P (fun g => g • e)).mass v = P.prob (fun g => g • e = v) := by
    rw [Law.prob_sum]; rfl
  rw [← transfer (flat (Aut X)) (fun g => g • e) H,Law.mean,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_assoc]
  change Fintype.card V * (push P (fun g => g • e)).mass v * H v = _
  rw [he]
  exact congrArg (· * H v) (root_uniform ht e v) |>.trans (one_mul _)

theorem exchange_avg {A Z : Type} [Fintype A] [Fintype Z] (Q : Law A) (P : Law Z)
    (n : ℕ) (F : A → List Z → ℝ) :
    Q.mean (fun a => avg P n (F a)) = avg P n (fun z => Q.mean fun a => F a z) :=
  exchange Q (raw P n) (fun a z => F a (List.ofFn z))

variable (ht : VertexTransitive X) (e : V) (r : ℕ) (P : Law T) (hq : q ∈ domain (Edge X))
include hq

theorem raw_forward (g : Aut X) (z : V) (hf : ForwardTest (lazyStep X q) n f) :
    avg (draw ht e r q P) n (productAt ht e g z f 0 n) ≤ 1 := by
  have he := raw_product ht e r P hq g z (fun _ => 1) n f
  simp only [mul_one] at he
  exact he.trans_le (forward_row (lazy_stochastic ht hq) (uniform_law ht r e) hf z (g • e))

theorem raw_reverse (z : V) (H : V → ℝ) (hh : ∀ x, 0 ≤ H x)
    (hf : ReverseTest (lazyStep X q) n f) :
    Fintype.card V * (flat (Aut X)).mean (fun g => avg (draw ht e r q P) n
      (fun x => productAt ht e g z f 0 n x * H (g • endpoint ht e x))) ≤ ∑ x, H x := by
  simp_rw [raw_product ht e r P hq]
  rw [flat_sum ht e]
  exact reverse_sum (lazy_stochastic ht hq) (uniform_law ht r e) hf hh z

end LinearCycles.Pieces
end
