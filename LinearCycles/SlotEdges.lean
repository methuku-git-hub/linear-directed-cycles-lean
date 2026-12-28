module

public import LinearCycles.MetricRegularity
public import LinearCycles.MetricVolume
public import LinearCycles.Marginals

/-! Symmetrize all the raw slot transitions. Their weights pay also
for the distance traveled in the underlying digraph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Geometry
open DirectedCycles Finset Real
open scoped Classical

variable {V : Type} {X : Digraph V} {K L : Kernel V} {x y z : V} {p q : ℝ}

open Kernel
variable [Fintype V] {I : Type} [Fintype I] {U : I → Kernel V} {g : I → ℕ} {c : I → ℝ}

def edge (c : I → ℝ) (U : I → Kernel V) (x y : V) :=
  ∑ i, c i * (U i x y + U i y x)

def Cheap (c : I → ℝ) (g : I → ℕ) :=
  (∀ i, 0 ≤ c i) ∧ (∑ i, 2*c i * exp (g i)) ≤ 1/2

omit [Fintype V] in
theorem edge_symmetric (c : I → ℝ) (U : I → Kernel V) (x y : V) :
    edge c U x y = edge c U y x := by
  exact sum_congr rfl fun i _ => by rw [add_comm (U i x y)]

theorem edge_mass (hu : ∀ i, Stochastic X (U i)) (c : I → ℝ) (x : V) :
    ∑ y, edge c U x y = ∑ i, 2*c i := by
  unfold edge
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,sum_add_distrib,(hu i).row,(hu i).col]
  ring

variable (hc : Cheap c g) (hu : ∀ i, Stochastic X (U i))
include hc hu

theorem edge_nonneg (x y : V) : 0 ≤ edge c U x y :=
  sum_nonneg fun i _ => mul_nonneg (hc.1 i) (add_nonneg ((hu i).nonneg _ _) ((hu i).nonneg _ _))

theorem edge_row (x : V) : ∑ y, edge c U x y ≤ 1/2 := by
  rw [edge_mass hu]
  exact le_trans (sum_le_sum fun i _ => le_mul_of_one_le_right
    (mul_nonneg (by norm_num) (hc.1 i)) (one_le_exp (Nat.cast_nonneg (g i)))) hc.2

theorem edge_light : Light (edge c U) :=
  ⟨edge_nonneg hc hu,fun x y => (single_le_sum
    (fun b _ => edge_nonneg hc hu x b) (mem_univ y)).trans (edge_row hc hu x)⟩

theorem slot_bound (i : I) (x y : V) : c i * U i x y ≤ best (edge c U) x y := by
  refine le_trans ?_ ((edge_light hc hu).edge x y)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ((hu i).nonneg y x)) (hc.1 i)).trans
    (single_le_sum (f := fun j => c j * (U j x y + U j y x))
      (fun j _ => mul_nonneg (hc.1 j) (add_nonneg ((hu j).nonneg _ _) ((hu j).nonneg _ _)))
      (mem_univ i))

theorem near_size (x : V) (t : ℝ) :
    ((near (edge c U) x t).card : ℝ) ≤ 2*exp t :=
  volume (edge_light hc hu) (edge_row hc hu) x t

theorem best_invariant : Sym X (best (edge c U)) := by
  intro a
  apply best_map (edge_light hc hu) a.toEquiv
  intro x y
  exact sum_congr rfl fun i _ => by rw [(hu i).inv,(hu i).inv]

omit hu in
theorem continuous_slots {W : Type} [TopologicalSpace W] {s : Set W}
    {A : W → I → Kernel V} (h : ∀ w ∈ s, ∀ i, Stochastic X (A w i))
    (ha : ∀ i a b, ContinuousOn (fun w => A w i a b) s) (x y : V) :
    ContinuousOn (fun w => best (edge c (A w)) x y) s := by
  apply continuous_best (fun w hw => edge_light hc (h w hw))
  exact fun a b => continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((ha i a b).add (ha i b a))

end LinearCycles.Geometry
end
