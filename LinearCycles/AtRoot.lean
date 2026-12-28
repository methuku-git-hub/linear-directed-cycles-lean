module

public import LinearCycles.CutEnvelope
public import LinearCycles.PairOrbit

/-! Root the stationary law at a prescribed starting frame by averaging over automorphisms fixing its origin. -/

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
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}
open Tests
variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}

def fixing (ht : VertexTransitive X) (e : V) : Law (Aut X) where
  mass g := if g • e = e then Fintype.card V * (flat (Aut X)).mass g else 0
  nonneg g := by
    split
    · exact mul_nonneg (Nat.cast_nonneg _) ((flat _).nonneg _)
    exact le_rfl
  norm := by
    have hh := root_uniform ht e e
    rw [Law.prob_sum,Finset.mul_sum] at hh
    simpa only [mul_ite,mul_zero] using hh

theorem fixed_at (hg : (fixing ht e).mass g ≠ 0) : g • e = e := by
  by_contra hn
  exact hg (ite_eq_right hn)

theorem orbit_root (ht : VertexTransitive X) (h : Aut X) (e v b : V) :
    orbitPair X e v (h • e) b = (fixing ht e).prob (fun g => h • g • v = b) := by
  rw [orbitPair,Law.prob_sum,Law.prob_sum,Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  have hm : (h*g) • e = h • e ↔ g • e = e := by
    rw [mul_smul]
    exact (MulAction.injective h).eq_iff
  simp only [Equiv.coe_mulLeft,mul_smul,fixing,flat]
  split_ifs <;> simp_all

def rotated (g : Aut X) (j : Fin (a.right+1)) (z : CutWord X p R a) :=
  turn (rotate g) (cutWord j z)

theorem cut_root (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (hs : a.fits R) (j : Fin (a.right+1)) (h : Aut X) (b : V) :
    cutAt ht e p R a w j (h • e) b =
      (cutLaw ht e p R a w).mean (fun z =>
        (fixing ht e).prob fun g => h • endpoint ht e (rotated g j z) = b) := by
  rw [cutAt,cutKernel,pair_average]
  refine Law.congr _ fun z _ => ?_
  have hi : z.1.val+1 ≤ R-j.val := by
    have := z.1.isLt
    have := j.isLt
    unfold Window.fits at hs
    omega
  unfold leftVertex vertex
  rw [position_eq _ _ _ hi]
  change orbitPair X (frame ht e ((List.ofFn z.2).take (z.1.val+1)) • e)
    (frame ht e ((List.ofFn z.2).take (z.1.val+1)) • endpoint ht e (cutWord j z))
    (h • e) b = _
  rw [pair_invariant,orbit_root ht h]
  unfold Law.prob
  apply Law.congr
  intro g hg
  simp only [rotated,endpoint_turn ht e g (fixed_at hg)]

end LinearCycles.Pieces
end
