module

public import LinearCycles.RecursiveCost

/-! Separate the costs of geometry and spacing from the information loss.
Bound all preceding lengths before treating the provisional last length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {ε : ℝ} {r t : ℕ → ℝ} {N : ℕ}

def Before (D : Model A V) (ε : ℝ) (n : ℕ) :=
  ∀ l < n, 0 < D.sigma l ∧ Joined D.law D.test ε l

structure Budget (D : Model A V) (ε : ℝ) (r t : ℕ → ℝ) (N : ℕ) : Prop where
  small : ε ≤ 1/2
  nonneg : 0 ≤ ε
  radius : ∀ l, 0 ≤ r l
  info : ∀ l, 0 ≤ t l
  cut : 4 * ∑ l ∈ Icc 2 N, (l:ℝ) * (r l + t l) ≤ ε
  single : ∀ x, x.length = 1 → D.early x = 1
  local_cost : ∀ n, 0 < n → n ≤ N → D.Before ε n → Paid D.law (D.omitLast n) r n

def Stage (D : Model A V) (ε : ℝ) (r t : ℕ → ℝ) (n : ℕ) :=
  0 < D.sigma n ∧ Joined D.law D.test ε n ∧ Paid D.law D.test (fun j => r j + t j) n

variable {D}
omit [Fintype V] in
theorem Budget.partial (h : Budget D ε r t N) (hn : n ≤ N) :
    4 * ∑ l ∈ Icc 2 n, (l:ℝ)*(r l + t l) ≤ ε :=
  (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn)
    (fun l _ _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (h.radius l) (h.info l))))
    (by norm_num : (0:ℝ) ≤ 4)).trans h.cut

omit [Fintype V] in
theorem Budget.first (h : Budget D ε r t N) : D.provisional 1 = 1 := by
  rw [provisional,preSum,← avg_const D.law 1 1]
  apply avg_congr
  intro x hx
  have he : (inside 0 1).erase (0,1) = ∅ := by
    ext i
    simp only [mem_erase,mem_inside,notMem_empty,iff_false,Ne,Prod.ext_iff]
    omega
  rw [pre,h.single x hx,strict,internal,hx,he,prod_empty,mul_one]

omit [Fintype V] in
theorem Budget.provisional_step (h : Budget D ε r t N) (hn : 0 < n) (hn' : n ≤ N)
    (hi : ∀ l < n, D.Stage ε r t l) :
    0 < D.provisional n ∧
    ∀ k, 0 < k → k < n → (1-ε)*D.sigma k * D.sigma (n-k) ≤ D.provisional n := by
  have hb : D.Before ε n := fun l hl => ⟨(hi l hl).1,(hi l hl).2.1⟩
  have hu (l) (hl : l ≤ n) :
      Paid D.law (D.omitLast n) (fun j => r j + t j) l := by
    rcases hl.eq_or_lt with e|e
    · subst l
      intro k hk hk'
      exact (h.local_cost n hn hn' hb k hk hk').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (h.info _)) (total_nonneg D.law (D.omit_unit n) _))
            (total_nonneg D.law (D.omit_unit n) _))
    exact paid_congr _ (fun _ hx => (D.omit_lt (hx.trans_lt e)).symm) (hi l e).2.2
  have hj := split_induction D.law (D.omit_unit n) h.small
    (fun i => add_nonneg (h.radius i) (h.info i)) hu (h.partial hn') n le_rfl
  have hl (k) (hk : 0 < k) (hk' : k < n) :
      (1-ε)*D.sigma k * D.sigma (n-k) ≤ D.provisional n := by
    have hp := hj k hk'.le
    rwa [D.omit_total hk',D.omit_total (by omega : n-k < n),D.full_total hn] at hp
  refine ⟨?_,hl⟩
  by_cases he : n = 1
  · rw [he,h.first]; norm_num
  exact lt_of_lt_of_le (mul_pos (mul_pos (by linarith [h.small]) (hi 1 (by omega)).1)
    (hi (n-1) (by omega)).1) (hl 1 (by omega) (by omega))

end LinearCycles.Intervals.Model
end
