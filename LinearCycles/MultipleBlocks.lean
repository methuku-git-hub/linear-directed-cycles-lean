module

public import LinearCycles.IsolateBlock

/-! Joint estimates for disjoint windows of equal length. Offsets are
absolute so that separating a prefix does not require relabeling positions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} [Fintype A] (P : Law A) {a b k n : ℕ} {f : List A → ℝ} {v : List A → ℝ} {ε p : ℝ}
variable {S : Finset ℕ} {d l : ℕ}

def inspect (v : List A → ℝ) (l d : ℕ) (S : Finset ℕ) (x : List A) :=
  ∏ i ∈ S, v (part x (i-d) (i-d+l))

def Spaced (S : Finset ℕ) (l : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → i + l ≤ j

omit [Fintype A] in
theorem inspect_nonneg (hv : ∀ x, 0 ≤ v x) (l d : ℕ) (S : Finset ℕ) (x : List A) :
    0 ≤ inspect v l d S x := prod_nonneg fun _ _ => hv _

omit [Fintype A] in
theorem inspect_prefix {x : List A} {i : ℕ} (v : List A → ℝ)
    (hs : Spaced S l) (hi : i ∈ S) (hm : ∀ j ∈ S, j ≤ i)
    (hr : ∀ j ∈ S, d ≤ j) :
    inspect v l d S x = inspect v l d (S.erase i) (part x 0 (i-d)) *
      v (part x (i-d) (i-d+l)) := by
  unfold inspect
  rw [← prod_erase_mul _ _ hi]
  congr 1
  apply prod_congr rfl
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  have ha := hs j hj' i hi (lt_of_le_of_ne (hm j hj') hne)
  have hb := hr j hj'
  rw [part_part _ (Nat.zero_le _) (by omega),zero_add,zero_add]

theorem joint_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (he : ε ≤ 1/2) (hj : ∀ i ≤ n, Joined P f ε i)
    (hp : 0 ≤ p) (hv : ∀ x, 0 ≤ v x)
    (hg : avg P l (insertTest f v) ≤ total P f l*p)
    (hs : Spaced S l) (hr : ∀ j ∈ S, d ≤ j ∧ j+l ≤ d+n) :
    avg P n (insertTest f (inspect v l d S)) ≤ total P f n * (4*p)^S.card := by
  induction S using Finset.strongInductionOn generalizing n with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · have hl : insertTest f (inspect v l d ∅) = weight f := by funext x; simp [insertTest,inspect]
      simp [hl,total]
    obtain ⟨i,hi,hm⟩ := exists_max_image S id hne
    change ∀ j ∈ S, j ≤ i at hm
    have ha := (hr i hi).1
    have hb := (hr i hi).2
    have hsub (j) (hj : j ∈ S.erase i) := mem_of_mem_erase hj
    have hu := ih (S.erase i) (erase_ssubset hi) (n := i-d)
      (fun j h => hj _ (by omega))
      (fun j hj k hk => hs j (hsub _ hj) k (hsub _ hk))
      (fun j h => by
        have hk := hsub _ h
        have hh := hs j hk i hi (lt_of_le_of_ne (hm _ hk) (mem_erase.mp h).1)
        exact ⟨(hr j hk).1,by omega⟩)
    have hx := isolate_block P hf (by omega : i-d ≤ i-d+l) (by omega : i-d+l ≤ n)
      (inspect_nonneg hv l d (S.erase i)) hv (fun _ => zero_le_one)
    simp only [show i-d+l-(i-d) = l by omega,mul_one,
      show insertTest f (fun _ => 1) = weight f from funext (fun _ => mul_one _)] at hx
    have hy : avg P n (insertTest f (inspect v l d S)) =
        avg P n (fun x => weight f x * (inspect v l d (S.erase i) (part x 0 (i-d)) *
          v (part x (i-d) (i-d+l)))) := by
      apply avg_congr
      intro x _
      exact congrArg (weight f x * ·) (inspect_prefix v hs hi hm (fun j h => (hr j h).1))
    rw [hy]
    refine hx.trans ?_
    have hn : 0 ≤ avg P l (insertTest f v) :=
      avg_nonneg P (fun x _ => mul_nonneg (weight_mem hf _).1 (hv x))
    have ht := total_nonneg P hf
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul hu hg hn
      (mul_nonneg (ht _) (by positivity))) (ht (n-(i-d+l)))
    refine hw.trans ?_
    rw [show S.card = (S.erase i).card + 1 from (card_erase_add_one hi).symm,pow_succ]
    have hy' := triple_total P hf he hj (by omega : i-d ≤ i-d+l) (by omega : i-d+l ≤ n)
    rw [show i-d+l-(i-d) = l by omega] at hy'
    linarith [mul_le_mul_of_nonneg_right hy' (show 0 ≤ p*(4*p)^(S.erase i).card by positivity)]

end LinearCycles.Intervals
end
