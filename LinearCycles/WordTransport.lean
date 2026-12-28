module

public import LinearCycles.CheapEndpoint

/-! Conditioning on disjoint outer words. For each first word, the sum of
the response of the last word over all middle endpoints is bounded. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {F G H U : List A → ℝ} {Y : List A → V} {p q : ℝ}

theorem via_output (P : Law A) (hg : ∀ v, avg P k (atEnd Y G v) ≤ p)
    (hp : 0 ≤ p) (W : V → ℝ) (hw : ∀ v, 0 ≤ W v) (hu : ∑ v, W v ≤ q) :
    avg P k (fun y => G y * W (Y y)) ≤ p * q := by
  have he (y : List A) : G y * W (Y y) = ∑ v, atEnd Y G v y * W v := by
    simp [atEnd,ite_mul]
  simp_rw [he]
  rw [avg_sum P k univ (fun v y => atEnd Y G v y * W v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hp)
  rw [Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [avg_scale_right]
  exact mul_le_mul_of_nonneg_right (hg _) (hw v)

theorem outer_words (P : Law A) {a r : ℕ} (hn : a+k+r = n)
    (hf : ∀ x, 0 ≤ F x) (hg : ∀ y, 0 ≤ G y)
    (hb : ∀ v, avg P k (atEnd Y G v) ≤ p) (hp : 0 ≤ p)
    (Z : List A → List A → List A → Prop)
    (hs : ∀ x, x.length = a → ∃ W : V → ℝ, (∀ v, 0 ≤ W v) ∧ ∑ v, W v ≤ q ∧
      ∀ y, y.length = k → avg P r (fun z => if Z x y z then H z else 0) ≤ W (Y y))
    (hu : ∀ x y z, x.length = a → y.length = k → z.length = r →
      U (x++y++z) ≤ F x * G y * (if Z x y z then H z else 0)) :
    avg P n U ≤ avg P a F * p * q := by
  subst n
  rw [avg_append,avg_append P a k,mul_assoc,← avg_scale_right]
  apply avg_mono
  intro x hx
  obtain ⟨W,hw,hw',hm⟩ := hs x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (via_output P hb hp W hw hw') (hf _))
  rw [← avg_scale]
  apply avg_mono
  intro y hy
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm y hy) (mul_nonneg (hf _) (hg _)))
  rw [← avg_scale]
  exact avg_mono P fun z hz => hu x y z hx hy hz

/-- The suffix response, stated with its unnormalized column mass. -/
def Suffix (D : Model A V) (r : ℕ) :=
  ∀ x : List A, ∀ v : V, ∃ W : V → ℝ, (∀ i, 0 ≤ W i) ∧ ∑ i, W i ≤ D.sigma r ∧
    ∀ y : List A, avg D.law r (fun z =>
      if D.last (x++y++z) = v then weight D.test z else 0) ≤ W (D.last y)

end LinearCycles.Intervals.Model
end
