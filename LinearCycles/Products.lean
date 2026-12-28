module

public import LinearCycles.CommonFuture

/-! Moments indexed by ordered lists of disjoint sets of choices. The
recursion successively removes all tests meeting the last selected set. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J : Type} (U : I → Finset J)

def rest (A : Finset I) (i : I) := A.filter fun j => Disjoint (U i) (U j)

def moment (f : I → ℝ) : ℕ → Finset I → ℝ
  | 0, _ => 1
  | n+1, A => ∑ i ∈ A, f i * moment f n (rest U A i)

theorem nonneg (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) (A : Finset I) :
    0 ≤ moment U f n A := by
  induction n generalizing A with
  | zero => simp [moment]
  | succ n ih => exact sum_nonneg fun i _ => mul_nonneg (hf i) (ih _)

theorem upper (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {v : ℝ} (n : ℕ) (A : Finset I)
    (hv : ∑ i ∈ A, f i ≤ v) : moment U f n A ≤ v^n := by
  induction n generalizing A with
  | zero => simp [moment]
  | succ n ih =>
    have hp := (sum_nonneg (s := A) (fun i _ => hf i)).trans hv
    rw [moment,pow_succ']
    refine le_trans (b := (∑ i ∈ A, f i) * v^n) ?_ (mul_le_mul_of_nonneg_right hv (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ ?_) (hf i)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hf j)).trans hv

theorem lower (f a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, a i ≤ f i)
    {v c : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (n : ℕ) (A : Finset I)
    (hcost : ∀ i, ∑ j ∈ A with ¬Disjoint (U i) (U j), a j ≤ c)
    (hs : v + ((n : ℝ)-1)*c ≤ ∑ i ∈ A, a i) :
    v^n ≤ moment U f n A := by
  induction n generalizing A with
  | zero => simp [moment]
  | succ n ih =>
    rw [moment,pow_succ']
    rw [Nat.cast_succ,add_sub_cancel_right] at hs
    have hl := le_trans (le_add_of_nonneg_right
      (by positivity : 0 ≤ (n:ℝ)*c)) hs
    apply le_trans (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ v^n))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    refine mul_le_mul (hf i) (ih _ ?_ ?_) (by positivity) ((ha i).trans (hf i))
    · intro j
      apply le_trans _ (hcost j)
      exact sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (filter_subset _ _)) (fun l _ _ => ha l)
    have he := sum_filter_add_sum_filter_not A (fun j => Disjoint (U i) (U j)) a
    unfold rest
    linarith [hcost i]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (S : I → Finset ι)
  (f : I → (∀ i, Ω i) → ℝ)
  (hd : ∀ i, Depends (S i) (f i))

include hd in
omit [Fintype ι] [∀ i, Fintype (Ω i)] in
theorem moment_depends (n : ℕ) (A : Finset I) :
    Depends (Ω := Ω) (A.biUnion S) (fun x => moment U (fun i => f i x) n A) := by
  intro x y h
  induction n generalizing A with
  | zero => simp [moment]
  | succ n ih =>
    simp only [moment]
    apply sum_congr rfl
    intro i hi
    rw [hd i x y (fun j hj => h j (mem_biUnion.mpr ⟨i,hi,hj⟩))]
    refine congrArg (fun z => f i y * z) (ih _ ?_)
    intro j hj
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp hj
    exact h j (mem_biUnion.mpr ⟨k,(mem_filter.mp hk).1,he⟩)

include hd in
theorem moment_mean
    (hi : ∀ i j, Disjoint (U i) (U j) → Disjoint (S i) (S j)) (n : ℕ) (A : Finset I) :
    (independent P).mean (fun x => moment U (fun i => f i x) n A) =
      moment U (fun i => (independent P).mean (f i)) n A := by
  induction n generalizing A with
  | zero => simp [moment]
  | succ n ih =>
    simp only [moment,Law.sum]
    apply sum_congr rfl
    intro i _
    have he : Disjoint (S i) ((rest U A i).biUnion S) := by
      apply disjoint_left.mpr
      intro j hj he
      obtain ⟨k,hk,he⟩ := mem_biUnion.mp he
      exact disjoint_left.mp (hi i k (mem_filter.mp hk).2) hj he
    exact (independent_mul P _ (hd i) (moment_depends U S f hd n (rest U A i)) he).trans
      (congrArg ((independent P).mean (f i) * ·) (ih _))

end LinearCycles.Allocation
end
