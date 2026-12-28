module

public import LinearCycles.TerminalBlock

/-! A reference with the final portion split off and all proper tests retained on the prefix. Omitting just the whole-prefix factor works even when the retained mass at the terminal length is zero. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {x : List A} {ε : ℝ}

def referenceWeight (n k : ℕ) (x : List A) :=
  strict D.test (part x 0 k) * weight D.test (part x k n)

def referenceMass (n k : ℕ) := avg D.law n (D.referenceWeight n k)

omit [Fintype V] in
theorem reference_nn (n k : ℕ) (x : List A) :
    0 ≤ D.referenceWeight n k x :=
  mul_nonneg (strict_mem D.test_unit _).1 (weight_mem D.test_unit _).1

omit [Fintype V] in
theorem strict_max {x : List A} (hx : 0 < x.length) :
    weight D.test x ≤ strict D.test x := by
  rw [weight_factor _ hx]
  exact mul_le_of_le_one_left (strict_mem D.test_unit _).1 (D.test_unit _).2

omit [Fintype V] in
theorem reject_le (hx : x.length = n) (hk : 0 < k) (hn : k ≤ n) :
    D.reject x ≤ D.referenceWeight n k x := by
  have hh : D.reject x ≤ strict D.test x :=
    (sub_le_self _ (weight_mem D.test_unit _).1).trans
      (mul_le_of_le_one_right (strict_mem D.test_unit _).1 (D.unit _).2)
  refine hh.trans ?_
  unfold referenceWeight
  rcases hn.eq_or_lt with rfl|hl
  · have he : inside 0 0 = ∅ := by ext i; simp only [mem_inside,notMem_empty,iff_false]; omega
    simp [part,← hx,weight,mass,he]
  have hu := strict_upper D.test_unit hk (hl.trans_eq hx.symm)
  rw [hx] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (D.strict_max (by rw [part_length _ _ (hl.le.trans_eq hx.symm)]; omega))
    (weight_mem D.test_unit _).1)

omit [Fintype V] in
theorem reference_pos (hd : 0 < D.removed n) (hk : 0 < k) (hn : k ≤ n) :
    0 < D.referenceMass n k := by
  have he : avg D.law n D.reject = D.removed n := avg_sub _ _ _ _
  exact hd.trans_le (he.symm.trans_le (avg_mono _ fun _ hx => D.reject_le hx hk hn))

omit [Fintype V] in
theorem strict_split (hk : 0 < k) (hn : k < n) :
    avg D.law n (strict D.test) ≤ D.sigma k * D.sigma (n-k) := by
  unfold sigma total
  rw [← avg_pair _ _ _ hn.le]
  apply avg_mono
  intro x hx
  have hh := strict_upper D.test_unit hk (hn.trans_eq hx.symm)
  rwa [hx] at hh

omit [Fintype V] in
theorem reference_eq (hk : k ≤ n) :
    D.referenceMass n k = avg D.law k (strict D.test) * D.sigma (n-k) :=
  avg_pair D.law _ _ hk

end LinearCycles.Intervals.Model
end
