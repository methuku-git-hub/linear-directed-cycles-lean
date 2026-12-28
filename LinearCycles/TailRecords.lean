module

public import LinearCycles.LocalFresh
public import LinearCycles.OrbitLoss
public import LinearCycles.WalkTail
public import LinearCycles.StationaryCut

/-! Use a fresh retained word for the independent tail. Averaging its translated endpoints gives the original transition kernel exactly. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}

open Tests Sampling
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
variable (hp : 0 < (model ht e p w).sigma n)

def tailEnd {p : Plan} (ht : VertexTransitive X) (e : V) (z : Word X p n) :=
  endpoint ht e (List.ofFn z)

theorem tail_saved (v : V) :
    (freshLaw (model ht e p w) hp).prob (fun z => tailEnd ht e z = v) =
      (model ht e p w).saved n v := by
  rw [Law.prob_sum,saved,entry,avg,Law.mean,Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  have he : (model ht e p w).last (List.ofFn z) = tailEnd ht e z := rfl
  by_cases h : tailEnd ht e z = v <;> simp [freshLaw,atEnd,he,h]

theorem tail_at (u v : V) (g : Aut X) :
    (freshLaw (model ht e p w) hp).prob
      (fun z => g • e = u ∧ g • tailEnd ht e z = v) =
    (if g • e = u then 1 else 0) * tailKernel ht e p w n u v := by
  by_cases hu : g • e = u
  · rw [ite_eq_left hu,one_mul]
    have hg : ∀ z : V, g • z = v ↔ z = g⁻¹ • v := fun z => by
      constructor
      · intro hh
        rw [← hh,inv_smul_smul]
      · intro hh
        rw [hh,smul_inv_smul]
    have hh := (model ht e p w).saved_at (n := n) ht (framed ht e p w) g (g⁻¹ • v)
    rw [smul_inv_smul,hu] at hh
    rw [tailKernel,hh,← tail_saved ht e p w hp]
    simp only [hu,true_and,hg]
  simp [Law.prob,hu]

theorem tail_stationary (u v : V) :
    stationary X (freshLaw (model ht e p w) hp) (fun _ => e) (tailEnd ht e) u v =
    tailKernel ht e p w n u v := by
  unfold stationary
  simp_rw [tail_at ht e p w hp]
  rw [Law.scale_right,← mul_assoc,← Law.prob,root_uniform ht,one_mul]

end LinearCycles.Pieces
end
