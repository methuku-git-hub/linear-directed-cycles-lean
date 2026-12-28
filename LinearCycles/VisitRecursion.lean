module

public import LinearCycles.VisitBudget

/-! The sum of the expected delayed charges on any initial stretch is at most six, uniformly in the boundary vertex and the number of pieces. -/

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
variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : VisitBudget ht e w τ dir N D M f β J) (hl : N < R)
include h

theorem VisitBudget.delay (g : Aut X) (x : List (Letters X p)) (m : ℕ) :
    exp (Encounters.rate M D * Encounters.total (readHits ht e f dir g x) m) ≤
      ∑ i ∈ Finset.range (m+1), hitCharge ht e p M D f dir i g x :=
  delay_bound h.large h.gap fun a _ _ => ⟨hits_nn ht e h.nn dir g x a,h.cap g x a⟩

theorem VisitBudget.step_test (hm : D ≤ m) (g : Aut X) (hx : x.length = m) :
    hitCharge ht e p M D f dir m g x ≤
      ∑ i ∈ Finset.range (m-D+1), nextHit ht e p M D f dir i g x := by
  have hp : 0 < m := h.gap.trans hm
  rw [hitCharge,Encounters.charge,ite_eq_right hp.ne',ite_eq_left hm,hits_edge _ _ _ _ _ hx hp]
  simp only [nextHit,← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.delay g x (m-D)) (edge_nn ht e h.nn p dir g x)

include s hl

theorem VisitBudget.step_sum (v : V) (hm : D ≤ m) (hm' : m ≤ N) :
    paidHit ht e w τ dir D M f β v m ≤
      ∑ i ∈ Finset.range (m-D+1), paidHit ht e w τ dir D M f β v i * J (m-i) := by
  let P := fun g x => ∑ i ∈ Finset.range (m-D+1), nextHit ht e p M D f dir i g x
  have hu := readPay_mono h.factor w dir v (n := m) (P := hitCharge ht e p M D f dir m)
    (Q := P) (fun g _ hx => h.step_test hm g hx)
  refine (mul_le_mul_of_nonneg_left hu (h.scales m)).trans ?_
  unfold P
  rw [readPay_sum ht e w τ dir m v _ (nextHit ht e p M D f dir),Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := mem_range.mp hi
  have he := h.charge_step s hl v (by omega : D ≤ m-i) (by omega : i+(m-i) ≤ N)
  rwa [show i+(m-i) = m by omega] at he

theorem VisitBudget.six (v : V) :
    ∑ m ∈ Finset.range (N+1), paidHit ht e w τ dir D M f β v m ≤ 6 :=
  delayed_sum h.gap h.prices h.budget (fun m _ => h.nonneg v m) (h.zero v).le
    (fun _ hi hu _ => h.short v hi hu) (fun _ hd hn => h.step_sum s hl v hd hn)

end LinearCycles.Pieces
end
