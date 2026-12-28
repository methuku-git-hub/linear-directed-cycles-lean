module

public import LinearCycles.Visit

/-! Three first-moment estimates for turns suffice, with explicit
constants independent of the size of the graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable [∀ e, Fintype (Ω e)] (P : ∀ e, Law (Ω e))
variable (C : Bool → ∀ e, Ω e → Prop)
  (y : (∀ e, Ω e) → Arc V → V)
  (s : (∀ e, Ω e) → Arc V → Arc V → Set V)

theorem cost_budget {d p m τ w : ℝ} (hd : 0 < d) (hw : 0 ≤ w)
    (ht : τ ≤ 1/10^15) (hm : p*m^2 ≤ 1/10^24) :
    10^6/d * (100*τ*w*d) + 2*(10^12/d^2) * (100*w*d*m * (100*p*d*m)) ≤ w/1000 := by
  calc
    _ = (10^8*τ + 2*10^16*(p*m^2))*w := by field_simp; ring
    _ ≤ 1/1000*w := mul_le_mul_of_nonneg_right (by linarith) hw
    _ = _ := by ring

theorem cheap {d p m τ : ℝ} (hd : 0 < d) (hp : 0 < p) (hm : 0 ≤ m)
    (ht : τ ≤ 1/10^15) (hs : p*m^2 ≤ 1/10^24) (hw : LocalWalk y s X r)
    (hn : ∀ i j, 0 ≤ W i j)
    (hf : ∀ e ∈ arcs Z W, inc e (misses P C y s X Z W) ≤ 100*τ*(p*W e.1 e.2)*d)
    (ha : ∀ e ∈ arcs Z W, inc e (fun q => ∑ v, visits P C s Z W q v) ≤ 100*(p*W e.1 e.2)*d*m)
    (hv : ∀ v, (∑ q, visits P C s Z W q v) ≤ 100*p*d*m) :
    Cheap (extent X r) P (charge C y s X r Z W d) Z W p := by
  intro e he
  have hw₀ := visits_nonneg (Z := Z) (W := W) P C s
  refine (through_sum (X := X) (r := r) e _ (by positivity) (misses_nonneg P C y s)
    (by positivity) hw₀ (mean_single P C y s hd) (mean_double P C y s hw hd)).trans ?_
  refine le_trans ?_ (cost_budget hd (mul_nonneg hp.le (hn _ _)) ht hs)
  apply add_le_add (mul_le_mul_of_nonneg_left (hf e he) (by positivity))
  exact mul_le_mul_of_nonneg_left ((sum_cap e hw₀ hv).trans
    (mul_le_mul_of_nonneg_right (ha e he) (by positivity))) (by positivity)

end LinearCycles.Tests
end
