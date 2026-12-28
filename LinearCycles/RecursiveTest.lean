module

public import LinearCycles.ForwardRecursion
public import LinearCycles.InformationLoss

/-! The interval recursion on independent words. Each letter records the raw
piece and its following boundary tag. The last tag need not be inspected.
The added information test uses the provisional endpoint probability. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

open Restriction
variable {A V : Type} [Fintype A] [Fintype V]

structure Model (A V : Type) [Fintype A] where
  law : Law A
  early : List A → ℝ
  unit : ∀ x, 0 ≤ early x ∧ early x ≤ 1
  last : List A → V
  tax : List A → ℝ
  score : ℕ → ℝ

namespace Model

variable (D : Model A V)

def pre (f : List A → ℝ) (x : List A) := strict f x * D.early x

def preSum (f : List A → ℝ) (n : ℕ) := avg D.law n (D.pre f)

def observed (f : List A → ℝ) (n : ℕ) (v : V) :=
  avg D.law n (fun x => if D.last x = v then D.pre f x else 0) / D.preSum f n

def update (f : List A → ℝ) (x : List A) :=
  D.early x * screen (D.score x.length) (D.score x.length+1)
    (Real.exp (-D.tax x) * D.observed f x.length (D.last x))

def test := solve D.update
def provisional (n : ℕ) := D.preSum D.test n
def sigma (n : ℕ) := total D.law D.test n

omit [Fintype V] in
theorem causal : Causal D.update := by
  intro x f g h
  have he (y : List A) (hy : y.length = x.length) : D.pre f y = D.pre g y := by
    rw [pre,pre,strict_congr (g := g) (fun z hz => h _ (by omega))]
  have hm : D.preSum f x.length = D.preSum g x.length := avg_congr _ he
  have hu : D.observed f x.length (D.last x) = D.observed g x.length (D.last x) := by
    rw [observed,observed,hm]
    congr 1
    apply avg_congr
    intro y hy
    rw [he y hy]
  rw [update,update,hu]

omit [Fintype V] in
theorem test_eq (x : List A) :
    D.test x = D.early x * screen (D.score x.length) (D.score x.length+1)
      (Real.exp (-D.tax x) * D.observed D.test x.length (D.last x)) :=
  D.causal.solution x

omit [Fintype V] in
theorem test_unit (x : List A) : 0 ≤ D.test x ∧ D.test x ≤ 1 := by
  rw [test_eq]
  exact ⟨mul_nonneg (D.unit _).1 (screen_mem _ _ _).1,
    (mul_le_of_le_one_right (D.unit _).1 (screen_mem _ _ _).2).trans (D.unit _).2⟩

omit [Fintype V] in
theorem pre_unit (x : List A) : 0 ≤ D.pre D.test x ∧ D.pre D.test x ≤ 1 :=
  ⟨mul_nonneg (strict_mem D.test_unit _).1 (D.unit _).1,
    (mul_le_of_le_one_right (strict_mem D.test_unit _).1 (D.unit _).2).trans
      (strict_mem D.test_unit _).2⟩

variable {n : ℕ}

def prior (h : 0 < D.provisional n) : Law (Fin n → A) where
  mass x := (raw D.law n).mass x * D.pre D.test (List.ofFn x) / D.provisional n
  nonneg x := div_nonneg (mul_nonneg ((raw _ _).nonneg _) (D.pre_unit _).1) h.le
  norm := by rw [← sum_div]; exact div_self h.ne'

def debit (h : 0 < D.provisional n) :=
  loss (D.prior h) (fun x => D.last (List.ofFn x)) (fun x => D.tax (List.ofFn x)) (D.score n)

theorem observed_eq (h : 0 < D.provisional n) (v : V) :
    (Info.push (D.prior h) (fun x => D.last (List.ofFn x))).mass v =
      D.observed D.test n v := by
  simp only [Info.push,prior,observed,avg,Law.mean,provisional,Finset.sum_div,mul_ite,
    mul_zero,ite_div,zero_div]

theorem factor_eq (h : 0 < D.provisional n) (x : Fin n → A) :
    D.test (List.ofFn x) = D.early (List.ofFn x) *
      retain (D.prior h) (fun z => D.last (List.ofFn z)) (fun z => D.tax (List.ofFn z)) (D.score n) x := by
  rw [test_eq,List.length_ofFn,retain,D.observed_eq]

end Model

end LinearCycles.Intervals
end
