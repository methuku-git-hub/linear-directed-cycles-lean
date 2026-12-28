module

public import LinearCycles.IndependentWords
public import LinearCycles.WindowsOfWords

/-! Factorization at arbitrary fixed positions of a raw word. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} [Fintype A] (P : Law A) {a b k n : ℕ} {f : List A → ℝ}

theorem avg_product {F G : List A → ℝ} (hk : k ≤ n)
    (h : ∀ x y, x.length = k → y.length = n-k → f (x++y) = F x * G y) :
    avg P n f = avg P k F * avg P (n-k) G := by
  conv_lhs => rw [← Nat.add_sub_of_le hk,avg_append]
  rw [← avg_scale_right]
  apply avg_congr
  intro x hx
  rw [← avg_scale]
  exact avg_congr _ (fun y hy => h x y hx hy)

theorem avg_pair (F G : List A → ℝ) (hk : k ≤ n) :
    avg P n (fun x => F (part x 0 k) * G (part x k n)) =
      avg P k F * avg P (n-k) G := by
  refine avg_product _ hk ?_
  intro x y hx hy
  have he : (x++y).length = n := by simp [hx,hy,hk]
  simp only [part,← he,List.take_length,← hx,List.drop_zero,List.drop_left,List.take_left]

theorem avg_triple (F G H : List A → ℝ) (ha : a ≤ b) (hb : b ≤ n) :
    avg P n (fun x => F (part x 0 a) * G (part x a b) * H (part x b n)) =
      avg P a F * avg P (b-a) G * avg P (n-b) H := by
  rw [← avg_pair P F G ha]
  refine avg_product _ hb ?_
  intro x y hx hy
  have he : (x++y).length = n := by simp [hx,hy,hb]
  simp only [part,← he,List.take_length,← hx,List.drop_zero,List.drop_left,List.take_left,
    List.take_append_of_le_length (ha.trans_eq hx.symm),List.take_length]

def total (P : Law A) (f : List A → ℝ) (n : ℕ) := avg P n (weight f)
def cost (P : Law A) (f : List A → ℝ) (n : ℕ) := avg P n (debt f)

variable (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
include hf

theorem total_nonneg (n : ℕ) : 0 ≤ total P f n :=
  avg_nonneg P (fun _ _ => prod_nonneg fun _ _ => (hf _).1)

theorem cost_nonneg (n : ℕ) : 0 ≤ cost P f n :=
  avg_nonneg P (fun _ _ => mul_nonneg (sub_nonneg.mpr (hf _).2)
    (prod_nonneg fun _ _ => (hf _).1))

theorem total_upper (hk : k ≤ n) : total P f n ≤ total P f k * total P f (n-k) := by
  unfold total
  rw [← avg_pair P _ _ hk]
  refine avg_mono _ fun x hx => ?_
  rw [weight_part _ _ (Nat.zero_le k) (by omega),weight_part _ _ hk hx.ge,weight,hx]
  exact mass_upper (fun _ => hf _) (Nat.zero_le k) hk

theorem total_defect (hk : k ≤ n) :
    total P f k * total P f (n-k) - total P f n ≤
    ∑ i ∈ crossing 0 k n, total P f i.1 * cost P f (rank i) * total P f (n-i.2) := by
  let F (i : Index) (x : List A) :=
    weight f (part x 0 i.1) * debt f (part x i.1 i.2) * weight f (part x i.2 n)
  have he : ∑ i ∈ crossing 0 k n, avg P n (F i) =
      ∑ i ∈ crossing 0 k n, total P f i.1 * cost P f (rank i) * total P f (n-i.2) := by
    refine sum_congr rfl fun i hi => ?_
    have hh := mem_crossing.mp hi
    exact avg_triple P (weight f) (debt f) (weight f) (by omega : i.1 ≤ i.2) hh.2.2.2
  rw [← he,← avg_sum]
  unfold total
  rw [← avg_pair P _ _ hk,← avg_sub]
  refine avg_mono _ fun x hx => ?_
  rw [weight_part _ _ (Nat.zero_le k) (by omega),weight_part _ _ hk hx.ge,weight,hx]
  refine (mass_split (f := factors f x) (fun _ => hf _) (Nat.zero_le _) hk).trans_eq ?_
  refine sum_congr rfl fun i hi => ?_
  have hh := mem_crossing.mp hi
  unfold F
  rw [weight_part _ _ (Nat.zero_le _) (by omega),debt_part _ _ (by omega) (by omega),
    weight_part _ _ (by omega) hx.ge]

end LinearCycles.Intervals
end
