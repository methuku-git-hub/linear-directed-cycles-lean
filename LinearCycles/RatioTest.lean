module

public import LinearCycles.TerminalBlock

/-! For a prescribed outer endpoint, an unexpectedly small inner
transition pays its own probability. The comparison works even at zeros. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {i j : ℕ} {J c : ℝ} {Q : V → ℝ} {U : List A → ℝ}

def smallAt (k : ℕ) (J c : ℝ) (y : List A) :=
  if J * D.saved k (D.last y) < c then weight D.test y else 0

def surge (i j : ℕ) (J : ℝ) (Q : V → ℝ) (x : List A) :=
  J * D.saved (j-i) (D.last (part x i j)) < Q (D.last x)

def exceptional (i j : ℕ) (J : ℝ) (Q : V → ℝ) (x : List A) : ℝ :=
  if D.surge i j J Q x then 1 else 0

omit [Fintype V] in
theorem smallAt_nonneg (k : ℕ) (J c : ℝ) (x : List A) : 0 ≤ D.smallAt k J c x := by
  unfold smallAt
  split
  · exact (weight_mem D.test_unit _).1
  exact le_rfl

omit [Fintype V] in
theorem smallAt_entry (hk : 0 < D.sigma k) (hJ : 0 < J) (hc : 0 ≤ c) (v : V) :
    avg D.law k (atEnd D.last (D.smallAt k J c) v) ≤ D.sigma k * (c/J) := by
  by_cases he : J * D.saved k v < c
  · have ha : avg D.law k (atEnd D.last (D.smallAt k J c) v) = D.entry k v := by
      apply avg_congr
      intro y hy
      by_cases hv : D.last y = v <;> simp [atEnd,smallAt,hv,he]
    rw [ha,mul_comm,← div_le_iff₀ hk,le_div_iff₀ hJ,mul_comm]
    exact he.le
  rw [show avg D.law k (atEnd D.last (D.smallAt k J c) v) = 0 from ?_]
  · exact mul_nonneg hk.le (div_nonneg hc hJ.le)
  rw [← avg_const D.law k 0]
  apply avg_congr
  intro y hy
  by_cases hv : D.last y = v <;> simp [atEnd,smallAt,hv,he]

theorem surge_at (hi : i ≤ j) (hj : j ≤ n) (hk : 0 < D.sigma (j-i))
    (hJ : 0 < J) (v : V) (hc : 0 ≤ Q v)
    (hu : ∀ x y z : List A, x.length = i → y.length = j-i → z.length = n-j →
      U (x++y++z) ≤ weight D.test x * weight D.test y * weight D.test z)
    (hs : D.Suffix (n-j)) :
    avg D.law n (atEnd D.last (fun z => U z * D.exceptional i j J Q z) v) ≤
      D.sigma i * (D.sigma (j-i)*(Q v/J)) * D.sigma (n-j) := by
  refine outer_words D.law (k := j-i) (a := i) (r := n-j) (by omega)
    (F := weight D.test) (H := weight D.test) (fun _ => (weight_mem D.test_unit _).1)
    (D.smallAt_nonneg _ _ _) (D.smallAt_entry hk hJ hc)
    (mul_nonneg hk.le (div_nonneg hc hJ.le)) (fun x y z => D.last (x++y++z) = v) ?_ ?_
  · intro x hx
    obtain ⟨W,hW,hq,hh⟩ := hs x v
    exact ⟨W,hW,hq,fun y _ => hh y⟩
  intro x y z hx hy hz
  have he : part (x++y++z) i j = y := by
    rw [part,show j = (x++y).length by simp [hx,hy,Nat.add_sub_of_le hi],List.take_left,← hx,
      List.drop_left]
  unfold atEnd exceptional surge smallAt
  by_cases hv : D.last (x++y++z) = v
  · simp only [he,hv,ite_true]
    split
    · rw [mul_one]; exact hu _ _ _ hx hy hz
    simp
  simp only [ite_eq_right hv,mul_zero,le_refl]

end LinearCycles.Intervals.Model
end
