module

public import LinearCycles.RecursiveTest

/-! Exact loss decomposition at a new length. Only the information test
is charged under the provisional law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

theorem sigma_eq (hn : 0 < n) (h : 0 < D.provisional n) :
    D.sigma n = (1 - D.debit h) * D.provisional n := by
  rw [debit,loss,sub_sub_cancel,Law.mean,Finset.sum_mul]
  unfold sigma total avg Law.mean
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [weight_factor _ (by simpa using hn),D.factor_eq h]
  simp only [prior,pre]
  field_simp

def omitLast (n : ℕ) (x : List A) :=
  if x.length = n then D.early x else D.test x

omit [Fintype V] in
theorem omit_unit (n : ℕ) (x : List A) :
    0 ≤ D.omitLast n x ∧ D.omitLast n x ≤ 1 := by
  unfold omitLast
  split
  · exact D.unit _
  exact D.test_unit _

omit [Fintype V] in
theorem omit_lt {x : List A} (hx : x.length < n) : D.omitLast n x = D.test x :=
  ite_eq_right hx.ne

omit [Fintype V] in
theorem omit_strict {x : List A} (hx : x.length = n) :
    strict (D.omitLast n) x = strict D.test x :=
  strict_congr fun _ hy => D.omit_lt (hy.trans_eq hx)

omit [Fintype V] in
theorem omit_total (h : k < n) : total D.law (D.omitLast n) k = D.sigma k :=
  total_congr _ fun _ he => D.omit_lt (he.trans_lt h)

omit [Fintype V] in
theorem full_total (hn : 0 < n) : total D.law (D.omitLast n) n = D.provisional n := by
  apply avg_congr
  intro x hx
  rw [weight_factor _ (by omega),D.omit_strict hx,omitLast,ite_eq_left hx,pre,mul_comm]

omit [Fintype V] in
theorem prior_upper (hk : 0 < k) (hk' : k < n) :
    D.provisional n ≤ D.sigma k * D.sigma (n-k) := by
  rw [← D.full_total (by omega : 0 < n),← D.omit_total hk',← D.omit_total (by omega : n-k < n)]
  exact total_upper D.law (D.omit_unit _) hk'.le

omit [Fintype V] in
theorem cost_total (f : List A → ℝ) (hn : 0 < n) :
    cost D.law f n = avg D.law n (strict f) - total D.law f n := by
  rw [total,← avg_sub]
  apply avg_congr
  intro x hx
  rw [debt,weight_factor _ (by omega)]
  ring

theorem new_cost (hn : 0 < n) (h : 0 < D.provisional n) :
    cost D.law D.test n = cost D.law (D.omitLast n) n + D.debit h * D.provisional n := by
  rw [D.cost_total _ hn,D.cost_total _ hn,D.full_total hn,
    show total D.law D.test n = _ from D.sigma_eq hn h,
    avg_congr D.law (f := strict (D.omitLast n)) (g := strict D.test) (fun _ hx => D.omit_strict hx)]
  ring

theorem paid (h : 0 < D.provisional n) {r t : ℕ → ℝ}
    (hp : Paid D.law (D.omitLast n) r n)
    (hl : D.debit h ≤ t n) : Paid D.law D.test (fun m => r m + t m) n := by
  intro k hk hk'
  have hu := hp k hk hk'
  rw [D.omit_total hk',D.omit_total (by omega : n-k < n)] at hu
  have hs := D.prior_upper hk hk'
  have ht : 0 ≤ t n := (show 0 ≤ D.debit h from loss_range.1).trans hl
  rw [D.new_cost (by omega) h]
  change _ ≤ (r n + t n) * D.sigma k * D.sigma (n-k)
  linarith [mul_le_mul hl hs h.le ht]

end LinearCycles.Intervals.Model
end
