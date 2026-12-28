module

public import LinearCycles.BestRoute

/-! Two units of total shortest-path weight suffice. Splitting at the first edge
bounds the largest row sum by one plus at most half that row sum. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Geometry
open DirectedCycles Finset Real
open scoped Classical

variable {V : Type} {X : Digraph V} {K L : Kernel V} {x y z : V} {p q : ℝ}

variable [Fintype V]

theorem first_bound (hk : Light K) (x y : V) :
    best K x y ≤ Kernel.stay x y + ∑ v, K x v * best K v y := by
  have hn : 0 ≤ Kernel.stay x y := by unfold Kernel.stay; split <;> norm_num
  have h (v) (_ : v ∈ univ) := mul_nonneg (hk.nonneg x v) (hk.positive v y)
  by_cases he : y = x
  · rw [he,hk.self]
    have ha := sum_nonneg h
    subst y
    simpa [Kernel.stay] using ha
  apply best_le
  intro p hp
  cases hp with
  | nil => exact (he rfl).elim
  | @step _ b _ _ g =>
    exact ((mul_le_mul_of_nonneg_left (g.bound hk) (hk.nonneg x b)).trans
      (single_le_sum h (mem_univ _))).trans (le_add_of_nonneg_left hn)

theorem best_total (hk : Light K) (hs : ∀ a, ∑ b, K a b ≤ 1/2) (x : V) :
    ∑ y, best K x y ≤ 2 := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun a => ∑ b, best K a b) ⟨x,mem_univ _⟩
  let M := ∑ b, best K z b
  have hm : 0 ≤ M := sum_nonneg fun b _ => hk.positive _ _
  have ha : M ≤ 1 + 1/2 * M := by
    refine (sum_le_sum (s := univ) fun y _ => first_bound hk z y).trans ?_
    rw [sum_add_distrib,sum_comm (f := fun y v => K z v * best K v y)]
    simp only [Kernel.stay,sum_ite_eq,mem_univ,ite_true,← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ v, K z v * M := sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hz v (mem_univ _)) (hk.nonneg z _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hs z) hm
  exact (hz x (mem_univ _)).trans (by change M ≤ 2; linarith)

def near (K : Kernel V) (x : V) (t : ℝ) := univ.filter fun y => exp (-t) ≤ best K x y

theorem volume (hk : Light K) (hs : ∀ a, ∑ b, K a b ≤ 1/2) (x : V) (t : ℝ) :
    ((near K x t).card : ℝ) ≤ 2 * exp t := by
  have hu := sum_le_sum (s := near K x t) fun y hy => (mem_filter.mp hy).2
  have hv : ∑ y ∈ near K x t, best K x y ≤ ∑ y, best K x y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hk.positive _ _
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv] at hu
  exact (div_le_iff₀ (exp_pos t)).mp ((hu.trans hv).trans (best_total hk hs x))

end LinearCycles.Geometry
end
