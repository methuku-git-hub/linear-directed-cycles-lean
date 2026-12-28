module

public import LinearCycles.EndpointInterval

/-! An exponential endpoint bound with only three candidate blocks.
This needs no count of all possible positions of long tag-free intervals. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real

variable {E : Finset ℕ} {ε t : ℝ}

theorem sum_selected (hk : 2 ≤ k) (hn : ∀ a ∈ E, a+k < n)
    (hb : D.Before ε n) (he : ε ≤ 1/2) (hp : 0 < D.provisional n)
    (hj : ∀ l, 0 < l → l < n → (1-ε)*D.sigma l * D.sigma (n-l) ≤ D.provisional n)
    (hs : ∀ r < n, D.Suffix r)
    (hl : ∀ x, x.length = n → D.pre D.test x ≠ 0 →
      ∃ d ∈ E, D.tax (part x d (d+k)) ≤ t) (v : V) :
    D.observed D.test n v ≤ E.card * (8 * exp (t-D.score k)) := by
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ avg D.law n (fun x => ∑ a ∈ E, D.selected a k t v x) := by
      apply avg_mono
      intro x hx
      by_cases hz : D.pre D.test x = 0
      · simp only [hz,ite_self]
        exact sum_nonneg fun _ _ => D.selected_nonneg _ _ _ _ _
      obtain ⟨d,hd,hu⟩ := hl x hx hz
      refine le_trans ?_ (single_le_sum (fun a _ => D.selected_nonneg a k t v x) hd)
      rw [selected,ite_eq_left hu]; exact le_rfl
    _ ≤ ∑ _ ∈ E, 8 * exp (t-D.score k) * D.provisional n := by
      rw [avg_sum D.law n E (fun a => D.selected a k t v)]
      exact sum_le_sum fun a ha =>
        D.selected_bound hk (hn a ha) hb he hj (hs _ (by have := hn a ha; omega)) t v
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem three_endpoints {tag : A → ℕ} {B : Finset ℕ} {H : ℕ} {α : ℝ}
    (hb : D.Before ε n) (he : ε ≤ 1/2) (hp : 0 < D.provisional n)
    (hj : ∀ l, 0 < l → l < n → (1-ε)*D.sigma l * D.sigma (n-l) ≤ D.provisional n)
    (hs : ∀ r < n, D.Suffix r)
    (ht : ∀ x, D.early x ≠ 0 → spacing B tag x ≠ 0) (hc : ∀ a, tag a = 0 ∨ tag a ∈ B)
    (hB : Lacunary B) (hH : 0 < H) (h₀ : ∀ i ∈ B, H ≤ i) (hu : D.tax = taxSum tag)
    (ha : 0 < α) (hL : 10000 ≤ α^2*n) (hh : 400 ≤ α*(H:ℝ)^9)
    (hn : 20 ≤ n) (hn' : 500 ≤ α*n) (hf : α*(↑(n/4 : ℕ):ℝ) ≤ D.score (n/4)) (v : V) :
    2 * D.observed D.test n v ≤ exp (-(α*n)/100) := by
  let k := n/4
  let E : Finset ℕ := {0,k,2*k}
  have hk : 2 ≤ k := by unfold k; omega
  have hm (a) (ha : a ∈ E) : a+k < n := by
    simp only [E,mem_insert,mem_singleton] at ha
    unfold k at *; omega
  have hw (x : List A) (hx : x.length = n) (hy : D.pre D.test x ≠ 0) :
      ∃ d ∈ E, D.tax (part x d (d+k)) ≤ α*n/20 := by
    rw [hu,← hx]
    exact low_tax (safe_prior ht hy) hc hB hH h₀ ha (by rwa [hx]) hh
      (by unfold k; omega) (by omega)
  have hx := D.sum_selected hk hm hb he hp hj hs hw v
  have hE : (E.card:ℝ) ≤ 3 := by
    have h : E.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    exact_mod_cast h
  have h₁ : (n:ℝ) ≤ 5*k := by exact_mod_cast (by unfold k; omega : n ≤ 5*k)
  change α*(k:ℝ) ≤ D.score k at hf
  have h₂ : (48:ℝ) ≤ exp (α*n/10) := by linarith [add_one_le_exp (α*n/10)]
  calc
    _ ≤ 2 * (3 * (8 * exp (α*n/20-D.score k))) :=
      mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right hE (by positivity)))
        (by norm_num)
    _ = 48 * exp (α*n/20-D.score k) := by ring
    _ ≤ exp (α*n/10) * exp (α*n/20-D.score k) := mul_le_mul_of_nonneg_right h₂ (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left h₁ ha.le]

end LinearCycles.Intervals.Model
end
