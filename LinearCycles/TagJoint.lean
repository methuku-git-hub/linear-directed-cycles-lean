module

public import LinearCycles.MultipleBlocks

/-! Joint estimates on single boundary tags at an arbitrary interior split,
using only information about strictly shorter words. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} [Fintype A] (P : Law A) {a b k n : ℕ} {f : List A → ℝ} {v : List A → ℝ} {ε p : ℝ}
variable {S : Finset ℕ} {d l : ℕ}

omit [Fintype A] in
theorem inspect_cut (v : List A → ℝ) {x : List A} (hk : k ≤ n)
    (h : ∀ i ∈ S, i < n) :
    inspect v 1 0 S x = inspect v 1 0 (S.filter fun i => i < k) (part x 0 k) *
      inspect v 1 k (S.filter fun i => ¬i < k) (part x k n) := by
  unfold inspect
  rw [← prod_filter_mul_prod_filter_not (s := S) (fun i => i < k)]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have := (mem_filter.mp hi).2
    rw [part_part _ (Nat.zero_le _) (by omega),zero_add,zero_add]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have := h i hi
  rw [part_part _ hk (by omega),← add_assoc,Nat.add_sub_of_le (by omega : k ≤ i)]
  simp

theorem strict_joint (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (he : ε ≤ 1/2) (hj : ∀ i < n, Joined P f ε i) (hk : 0 < k) (hk' : k < n)
    (hp : 0 ≤ p) (hv : ∀ x, 0 ≤ v x)
    (hg : avg P 1 (insertTest f v) ≤ total P f 1 * p) (h : ∀ i ∈ S, i < n) :
    avg P n (fun x => strict f x * inspect v 1 0 S x) ≤
      (4*p)^S.card * total P f k * total P f (n-k) := by
  let L := S.filter (fun i => i < k)
  let R := S.filter (fun i => ¬ i < k)
  have hs (T : Finset ℕ) : Spaced T 1 := fun _ _ _ _ e => e
  have hl := joint_bound P hf he (fun i hi => hj i (hi.trans_lt hk')) hp hv hg
    (hs L) (d := 0) (fun i hi => ⟨Nat.zero_le _,by simpa using (mem_filter.mp hi).2⟩)
  have hr := joint_bound P hf he (n := n-k) (fun i hi => hj i (by omega)) hp hv hg
    (hs R) (d := k) (fun i hi => by
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      have := h i ha
      omega)
  have ht : 0 ≤ avg P (n-k) (insertTest f (inspect v 1 k R)) :=
    avg_nonneg P fun _ _ => mul_nonneg (weight_mem hf _).1 (inspect_nonneg hv _ _ _ _)
  have hu := mul_le_mul hl hr ht (mul_nonneg (total_nonneg P hf _) (by positivity))
  rw [← avg_pair P _ _ hk'.le] at hu
  refine le_trans ?_ (hu.trans_eq ?_)
  · apply avg_mono
    intro x hx
    have hm := strict_upper hf hk (hk'.trans_eq hx.symm)
    rw [hx] at hm
    refine (mul_le_mul_of_nonneg_right hm (inspect_nonneg hv _ _ _ _)).trans_eq ?_
    rw [inspect_cut v hk'.le h]
    unfold insertTest L R
    ring
  have hc : L.card + R.card = S.card := card_filter_add_card_filter_not _
  rw [← hc,pow_add]
  ring

end LinearCycles.Intervals
end
