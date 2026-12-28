module

public import LinearCycles.GapThreshold

/-! Exponential moment of the number of slots in a fixed neighborhood of a comparison list. The coefficient of the squared waiting time is independent of all lengths. -/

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
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}

theorem wait_charge (hd : 0 < δ) (hb : 0 ≤ B) (hk : SufficientWait r δ B K)
    (hj : waitLength K b ≤ j) :
    gapCost r δ (2*B*exp (2*b)) j ≤ 1/2 * (1/(j:ℝ)^2) := by
  have hm : 1 ≤ j := by have := hk.1.trans ((wait_large K b).trans hj); omega
  have hs : decay δ j = decay (δ/2) j * decay (δ/2) j := by
    rw [decay,decay,← exp_add]
    congr 1
    ring
  have he : decay (δ/2) j ≤ decayCost (δ/2) * (1/(j:ℝ)^2) := by
    refine le_trans ?_ (decay_square (by positivity : 0 < δ/2) hm)
    exact le_mul_of_one_le_left (decay_pos _ _).le (by simp)
  rw [gapCost,hs,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg (gapPrefix_nn _ hd (by positivity))
    (decay_pos _ _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wait_discount hd hb hk hj) (by positivity)

theorem wait_budget (hd : 0 < δ) (hb : 0 ≤ B) (hk : SufficientWait r δ B K) (b N : ℕ) :
    Encounters.tail (gapCost r δ (2*B*exp (2*b))) (waitLength K b) N ≤ 1/2 := by
  have hm := hk.1.trans (wait_large K b)
  have hh := square_tail (Icc (waitLength K b) N) (by decide : 1 ≤ 1)
    fun i hi => hm.trans (mem_Icc.mp hi).1
  unfold Encounters.tail
  refine (sum_le_sum fun i hi => wait_charge hd hb hk (mem_Icc.mp hi).1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by norm_num) (by simpa using hh)

theorem walk_neighbors (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B) (hb : 0 ≤ B) (b : ℕ) :
    ShellCount (walkMetric ht e p w) (neighborhood (walkMetric ht e p w) U₀ z₁ b)
      (2*B*exp (2*b)) :=
  hv.neighbors hb (walk_light ht e p w) (walk_symm ht e p w) (metric_volume _ _ _ _ _ _) (by positivity)

theorem CoreClass.neighborhood_moment (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (hf : FitsCore R c (i,j))
    (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B) (hb : 0 ≤ B)
    (hk : SufficientWait p.radius (1/400) B K) (b : ℕ) :
    classMean (cutLaw ht e p R c w) A
      (fun z => exp (Encounters.rate ((p.radius+3:ℕ):ℝ) (waitLength K b) / 2 *
        coreCount ht e i j (insideSet (neighborhood (walkMetric ht e p w) U₀ z₁ b))
          true (R-(i+j)) z)) ≤ 12 :=
  h.set_moment s hf (by have := hk.1.trans (wait_large K b); omega)
    (walk_neighbors ht e p w hv hb b) (by positivity) (wait_budget (by norm_num) hb hk b)

end LinearCycles.Pieces
end
