module

public import LinearCycles.LayoutBill
public import LinearCycles.CrossTail

/-! Combine the layout estimates, paying for all lengths with the summable inverse-square bound. -/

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
variable {Y : List (Letters X p) → ℕ → ℝ} {N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}
variable {P : Law T} {G : T → List (Letters X p)} {D : Model (Letters X p) V}
variable {side : Bool}
variable {J : p.sizes} {y z' r' : List (Letters X p)} {m₀ : ℕ}
variable {j₁ : Fin ((cutWindow B R).right+1)}
open Geometry
variable {Y₀ : List (Letters X p) → V} {S₀ : List (Letters X p) → Finset V}
variable {i₀ : Pair p.radius}
variable {A : Type} [Fintype A] {Q : Law A} {G' : A → List (Letters X p)}
variable {l₁ l₂ l₃ : ℕ}
variable {v₁ : Bool × ℕ × ℕ × ℕ}

theorem geometry_sum (ht : VertexTransitive X) (e : V)
    (p : Plan) (w : Edge X → ℝ) (R i : ℕ) (r y : List (Letters X p))
    (M : Model (Letters X p) V) :
    freeMean M (fun _ => geometryLoss ht e p w R) i r y =
      ∑ n ∈ Icc p.cutoff (3*R), ∑ v ∈ layouts R n,
        freeMean M (fun _ => fare ht e p w n v) i r y := by
  unfold geometryLoss
  rw [free_sum M _ (fun n x r y => ∑ v ∈ layouts R n, fare ht e p w n v x r y)]
  exact sum_congr rfl fun n _ => free_sum M _ (fare ht e p w n) _ _ _

theorem Selected.geometry_bill (s : Selected ht e p α ε H C u L b w R)
    (h : Dimensions α ε C B R) (hB : 0 < B)
    (hm : ∀ side, LocalEnd (model ht e p w) C B side P G)
    (j : Fin ((cutWindow B R).right+1)) (hg : g • e = e) :
    bill ht e p w R (cutWindow B R) j g P G (freeMean (model ht e p w)
      (fun _ => geometryLoss ht e p w R)) ≤ geometryBudget p α C B := by
  have ha := s.plan.bounds.alpha
  have hp := s.plan.bounds.geo
  have hf := (crossHalf_bounds C B ha s.plan.wide.upper).1
  have hc : 0 ≤ geometryBudget p α C B :=
    mul_nonneg (tailFactor_nonneg _ _ hf.le) (by unfold tailCharge; positivity)
  simp only [bill,geometry_sum,Law.sum]
  refine le_trans (b := ∑ n ∈ Icc p.cutoff (3*R), geometryBudget p α C B*(1/(n:ℝ)^2))
    (sum_le_sum fun n hn => ?_) ?_
  · have hu := (mem_Icc.mp hn).1
    refine le_trans (sum_le_sum fun v hv => s.layout_bill h hB hm j hg hu hv) ?_
    rw [sum_const,nsmul_eq_mul]
    exact layout_cost ha (by omega) hu C B R
  rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right hc
  simpa using square_tail (Icc p.cutoff (3*R)) (by decide : 1 ≤ 1)
    (fun i hi => by have := (mem_Icc.mp hi).1; omega)

theorem Selected.geometry_small (s : Selected ht e p α ε H C u L b w R)
    (hv : Wide (crossHalf α C B) ε u) :
    geometryBudget p α C B ≤ tailFactor C B (crossHalf α C B)*(ε/12) := by
  unfold geometryBudget
  simp only [s.plan.radius,s.plan.cutoff]
  exact mul_le_mul_of_nonneg_left hv.tail (tailFactor_nonneg _ _ hv.alpha.le)

end LinearCycles.Pieces
end
