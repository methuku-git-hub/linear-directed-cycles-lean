module

public import LinearCycles.WalkSnapshot
public import LinearCycles.ReverseBlock
public import LinearCycles.SegmentAtom

/-! The observation in a fixed window depends, up to a uniform change of frame, only on the block ending at the final cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
open Tests
variable {f : ℕ → Observation V → ℝ}

variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)

theorem seen_mean (hi : i+1+t ≤ R-j) (z : Word X p R) (f : ℕ → Observation V → ℝ) :
    (flat (Aut X)).mean (fun g => ∏ k ∈ range t, f k (seen ht e p R j i k (g,z))) =
      productMean ht e p f t (part (List.ofFn z) (i+1) (R-j)) := by
  let x := List.ofFn z
  let h := frame ht e (x.take (i+1))
  unfold productMean Law.mean
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  refine congrArg ((flat (Aut X)).mass g * ·) ?_
  calc
    _ = productAt ht e g (g • position ht e (R-j) x) f (i+1) t x := by
      refine prod_congr rfl fun k _ => ?_
      change f k (g • position ht e (i+k+1) x,g • mid ht e (i+k+1) x,
        g • position ht e (R-j) x) = _
      rw [show i+k+1=i+1+k by omega]
    _ = _ := by
      rw [product_part ht e g _ _ x hi (by simp [x]),position_eq ht e x (by omega : i+1 ≤ R-j)]
      unfold throughWord
      simp only [Equiv.coe_mulRight,h,mul_smul]
      rfl

theorem observed_mean (hi : i+1+t ≤ R-j) (F : Word X p R → ℝ) (f : ℕ → Observation V → ℝ) :
    (baseLaw ht e p R w).mean (fun z => F z.2 * ∏ k ∈ range t, f k (seen ht e p R j i k z)) =
    ((model ht e p w).terminalLaw R).mean (fun z => F z *
      productMean ht e p f t (part (List.ofFn z) (i+1) (R-j))) := by
  rw [baseLaw,translate_mean,exchange]
  apply Law.congr
  intro z _
  dsimp only
  rw [Law.scale,seen_mean ht e p hi]

end LinearCycles.Pieces
end
