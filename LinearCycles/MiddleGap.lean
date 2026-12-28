module

public import LinearCycles.SlotResponse

/-! Leave the first and last pieces outside a middle block. The middle block
pays for the small endpoint atom and the last block pays for the target volume. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {X : Digraph V} {e : V} {Y : List A → V}
variable {a m r : ℕ} {ε b c : ℝ}

def meets (S : List A → Finset V) (Y : List A → V) (x : List A) :=
  if Y x ∈ S x then strict D.test x else 0

omit [Fintype V] in
theorem strict_three (x y z : List A) (hy : 0 < y.length) (hz : 0 < z.length) :
    strict D.test (x++y++z) ≤ weight D.test x * weight D.test y * weight D.test z := by
  have h := strict_upper D.test_unit (by simp; omega : 0 < (x++y).length)
    (by simp [hz] : (x++y).length < (x++y++z).length)
  simp only [part,List.take_length,List.drop_left,List.take_left,List.drop_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (D.append_upper _ _) (weight_mem D.test_unit _).1)

variable {D} (hf : D.Framed X e) (ht : VertexTransitive X)
include hf ht

theorem gap_bound (hn : a+m+r = n) (ha : 0 < a) (hm : 0 < m) (hr : 0 < r)
    (hy : D.LastSlot X e Y) (S : List A → Finset V)
    (hs : ∀ x y : List A, 0 < x.length → S (x++y) = S x)
    (hv : ∀ x, ((S x).card:ℝ) ≤ b) (hc : 0 ≤ c)
    (hu : ∀ v, D.entry m v ≤ c*D.sigma m) :
    avg D.law n (D.meets S Y) ≤ (c*b) * (D.sigma a * D.sigma m * D.sigma r) := by
  have hw := outer_words D.law hn (U := D.meets S Y)
    (F := weight D.test) (G := weight D.test) (H := weight D.test)
    (fun _ => (weight_mem D.test_unit _).1) (fun _ => (weight_mem D.test_unit _).1) hu
    (mul_nonneg hc (total_nonneg _ D.test_unit _)) (fun x y z => Y (x++y++z) ∈ S x)
    (q := b * D.sigma r)
    (fun x _ => by
      obtain ⟨W,hW,hq,hh⟩ := hy.response hf ht hr x (S x) (hv x)
      refine ⟨W,hW,hq,fun y _ => le_trans ?_ (hh y)⟩
      apply avg_mono
      intro z _
      simp)
  refine (hw ?_).trans_eq ?_
  · intro x y z hx hy hz
    rw [meets,hs (x++y) z (by simp; omega),hs x y (by omega)]
    split
    · exact D.strict_three x y z (by omega) (by omega)
    simp
  change D.sigma a * _ * _ = _
  ring

omit hf ht [Fintype V] in
theorem compare_split (D : Model A V) (hn : a+m+r = n)
    (ha : 0 < a) (hr : 0 < r) (hk : k = a ∨ k = a+m)
    (hb : D.Before ε n) (he : ε ≤ 1/2) :
    D.sigma a * D.sigma m * D.sigma r ≤ 2*D.sigma k*D.sigma (n-k) := by
  have hp (j : ℕ) : 0 ≤ D.sigma j := total_nonneg _ D.test_unit _
  rcases hk with hk|hk <;> rw [hk]
  · have h := isolate D.law D.test_unit he (hb (m+r) (by omega)).2 (by omega : m ≤ m+r)
    rw [Nat.add_sub_cancel_left] at h
    rw [show n-a = m+r by omega]
    change D.sigma m * D.sigma r ≤ 2*D.sigma (m+r) at h
    linarith [mul_le_mul_of_nonneg_left h (hp a)]
  have h := isolate D.law D.test_unit he (hb (a+m) (by omega)).2 (by omega : a ≤ a+m)
  rw [Nat.add_sub_cancel_left] at h
  rw [show n-(a+m) = r by omega]
  exact mul_le_mul_of_nonneg_right h (hp r)

end LinearCycles.Intervals.Model
end
