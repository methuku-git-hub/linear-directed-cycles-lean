module

public import LinearCycles.WordTransport
public import LinearCycles.LowTax

/-! Bound the contribution of a single fixed inexpensive internal block
to a prescribed endpoint of the full provisional walk. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {ε t : ℝ} {a : ℕ}

omit [Fintype V] in
theorem append_upper (x y : List A) :
    weight D.test (x++y) ≤ weight D.test x * weight D.test y := by
  have h := mass_upper (f := factors D.test (x++y)) (fun _ => D.test_unit _)
    (Nat.zero_le x.length) (by simp : x.length ≤ (x++y).length)
  rw [← weight_part _ _ (Nat.zero_le x.length) (by simp : x.length ≤ (x++y).length),
    ← weight_part _ _ (by simp : x.length ≤ (x++y).length) le_rfl] at h
  simpa only [part,List.take_length,List.drop_left,List.take_left,List.drop_zero] using (show weight D.test (x++y) ≤ _ from h)

omit [Fintype V] in
theorem pre_three (x y z : List A) (hy : 0 < y.length) (hz : 0 < z.length) :
    D.pre D.test (x++y++z) ≤ weight D.test x * weight D.test y * weight D.test z := by
  have h := strict_upper D.test_unit (by simp; omega : 0 < (x++y).length)
    (by simp [hz] : (x++y).length < (x++y++z).length)
  simp only [part,List.take_length,List.drop_left,List.take_left,List.drop_zero] at h
  exact (mul_le_of_le_one_right (strict_mem D.test_unit _).1 (D.unit _).2).trans
    (h.trans (mul_le_mul_of_nonneg_right (D.append_upper _ _) (weight_mem D.test_unit _).1))

def selected (a k : ℕ) (t : ℝ) (v : V) (x : List A) :=
  if D.tax (part x a (a+k)) ≤ t then atEnd D.last (D.pre D.test) v x else 0

omit [Fintype V] in
theorem selected_nonneg (a k : ℕ) (t : ℝ) (v : V) (x : List A) :
    0 ≤ D.selected a k t v x := by
  unfold selected atEnd
  split_ifs <;> first | exact (D.pre_unit _).1 | exact le_rfl

theorem selected_bound (hk : 2 ≤ k) (hn : a+k < n) (hb : D.Before ε n)
    (he : ε ≤ 1/2) (hj : ∀ l, 0 < l → l < n → (1-ε)*D.sigma l * D.sigma (n-l) ≤ D.provisional n)
    (hs : D.Suffix (n-(a+k))) (t : ℝ) (v : V) :
    avg D.law n (D.selected a k t v) ≤ 8 * exp (t-D.score k) * D.provisional n := by
  have ht (j) : 0 ≤ D.sigma j := total_nonneg _ D.test_unit j
  have h₁ := isolate D.law D.test_unit he (hb (a+k) hn).2 (by omega : a ≤ a+k)
  rw [Nat.add_sub_cancel_left] at h₁
  change D.sigma a * D.sigma k ≤ 2*D.sigma (a+k) at h₁
  have h₂ : D.sigma (a+k) * D.sigma (n-(a+k)) ≤ 2 * D.provisional n := by
    have hh := mul_nonneg (ht (a+k)) (ht (n-(a+k)))
    linarith [hj (a+k) (by omega) hn,mul_le_mul_of_nonneg_right he hh]
  have h₃ : D.sigma a * D.sigma k * D.sigma (n-(a+k)) ≤ 4 * D.provisional n := by
    linarith [mul_le_mul_of_nonneg_right h₁ (ht (n-(a+k)))]
  have h₄ (x : List A) (_ : x.length = a) := hs x v
  have hw := outer_words D.law (U := D.selected a k t v)
    (show a+k+(n-(a+k)) = n by omega)
    (F := weight D.test) (H := weight D.test) (fun _ => (weight_mem D.test_unit _).1)
    (D.cheap_nonneg t) (D.cheap_bound hk (by omega : k < n) hb he t)
    (mul_nonneg (by positivity) (ht _)) (fun x y z => D.last (x++y++z) = v)
    (fun x hx => by
      obtain ⟨W,hW,hq,hh⟩ := h₄ x hx
      exact ⟨W,hW,hq,fun y _ => hh y⟩)
  refine (hw ?_).trans ?_
  swap
  · change D.sigma a * _ * _ ≤ _
    linarith [mul_le_mul_of_nonneg_right h₃ (exp_pos (t-D.score k)).le]
  intro x y z hx hy hz
  have hp : part (x++y++z) a (a+k) = y := by
    rw [part,show a+k = (x++y).length by simp [hx,hy],List.take_left,← hx,List.drop_left]
  rw [selected,hp,cheap,atEnd]
  split_ifs <;> first | exact D.pre_three x y z (by omega) (by omega) | simp

end LinearCycles.Intervals.Model
end
