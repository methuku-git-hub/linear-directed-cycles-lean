module

public import LinearCycles.ReturnJoin

/-! Estimate a long constituent using the two-site law. Both endpoints are always visited, so a distant visit relative to either endpoint is charged to a two-site observation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

def brief (a : ℝ) (ha : 0 ≤ a) : Counts :=
  ⟨a,0,0,0,0,ha,le_rfl,le_rfl,le_rfl,le_rfl⟩

def probe (far : V → V → Prop) (x y v : V) (a : ℝ) (ha : 0 ≤ a) : Counts where
  seen := a
  wide := if far x y then 1 else 0
  front := if far x v then a else 0
  back := if far v y then a else 0
  cost := 0
  seen_nn := ha
  wide_nn := by split <;> norm_num
  front_nn := by split <;> first | exact ha | exact le_rfl
  back_nn := by split <;> first | exact ha | exact le_rfl
  cost_nn := le_rfl

variable (P : Paths X K A)

theorem zero_cost (f : A → Counts) (hc : ∀ a, (f a).cost = 0)
    (hδ : 0 ≤ M * δ) : P.bill (fun a => (f a).cost) ≤ M*δ := by
  simp only [hc,P.bill_zero,hδ]

theorem brief_bound {f : A → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : P.bill f ≤ M) (hδ : 0 ≤ M * δ) :
    Bounds P (fun a => brief (f a) (hf a)) M δ := by
  refine ⟨hs,?_,?_,?_,zero_cost P _ (fun _ => rfl) hδ⟩
  all_goals intros; simp [brief,Paths.measure,row,col,hδ]

theorem restrict_measure {f g : A → ℝ}
    (hh : ∀ a, P.value u v a ≠ 0 → f a ≤ g a) :
    P.measure f u v ≤ P.measure g u v := by
  refine sum_le_sum fun a _ => ?_
  rcases (P.nonneg u v a).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hh a h.ne') h.le

theorem below_row {f g : A → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hh : ∀ v a, P.value u v a ≠ 0 → f a ≤ g a) :
    row (P.measure f) u ≤ P.bill g :=
  (sum_le_sum fun v _ => restrict_measure P (hh v)).trans
    (single_le_sum (f := fun i => ∑ j, P.measure g i j)
      (fun _ _ => sum_nonneg fun _ _ => P.measure_nn hg _ _) (mem_univ u))

theorem below_col {f g : A → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hh : ∀ u a, P.value u v a ≠ 0 → f a ≤ g a) :
    col (P.measure f) v ≤ P.bill g := by
  rw [Paths.bill,sum_comm]
  exact (sum_le_sum fun u _ => restrict_measure P (hh u)).trans
    (single_le_sum (f := fun i => ∑ j, P.measure g j i)
      (fun _ _ => sum_nonneg fun _ _ => P.measure_nn hg _ _) (mem_univ v))

end Returns
end LinearCycles.Sampling
end
