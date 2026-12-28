module

public import LinearCycles.AtRoot
public import LinearCycles.SetTagCost
public import LinearCycles.GuessMix

/-! Represent each kernel by an independent word read in any incoming frame. Literal concatenation then implements convolution. -/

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
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}

def Samples (ht : VertexTransitive X) (e : V) (p : Plan) (P : Law T)
    (G : T → List (Letters X p)) (K : Kernel V) :=
  ∀ (h : Aut X) (f : V → ℝ), P.mean (fun z => f (h • endpoint ht e (G z))) =
    ∑ v, K (h • e) v * f v

theorem sample_of_prob (h : ∀ (g : Aut X) (b : V),
    K (g • e) b = P.prob (fun z => g • endpoint ht e (G z) = b)) :
    Samples ht e p P G K := by
  intro g f
  simp_rw [h,Law.prob,← P.scale_right]
  rw [← P.sum]
  apply P.congr
  intro z _
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem Samples.append (h : Samples ht e p P G K) (h' : Samples ht e p Q F K') :
    Samples ht e p (tensor P Q) (fun z => G z.1 ++ F z.2) (conv K K') := by
  intro g f
  rw [tensor_mean]
  simp only [endpoint_append,← mul_smul,h' _ f]
  have hh := h g (fun u => ∑ v, K' u v * f v)
  simp only [endpoint,← mul_smul] at hh
  refine hh.trans ?_
  simp only [conv,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

theorem sample_cut (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (hs : a.fits R) (j : Fin (a.right+1)) :
    Samples ht e p (tensor (cutLaw ht e p R a w) (fixing ht e))
      (fun z => rotated z.2 j z.1) (cutAt ht e p R a w j) := by
  apply sample_of_prob
  intro h b
  rw [cut_root _ _ _ _ hs,Law.prob,tensor_mean]
  rfl

def endLaw (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window) (w : Edge X → ℝ) :=
  tensor (flat (Fin (a.right+1))) (tensor (cutLaw ht e p R a w) (fixing ht e))

def readCut (z : Fin (a.right+1) × CutWord X p R a × Aut X) := rotated z.2.2 z.1 z.2.1

theorem sample_trimmed (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (hs : a.fits R) :
    Samples ht e p (endLaw ht e p R a w) readCut (trimmed ht e p R a w) := by
  intro g f
  rw [endLaw,tensor_mean]
  simp only [readCut,sample_cut ht e p w hs _ g f]
  simp only [trimmed,blend,Law.mean,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

end LinearCycles.Pieces
end
