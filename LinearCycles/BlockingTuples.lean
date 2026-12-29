module

public import LinearCycles.BlockingMoment
public import LinearCycles.TupleUpper

/-! Sum over all ordered tuples, with repetitions. For tuples using a specified coordinate, mark a position occupied by it. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

open Allocation

def sources (t : Fin k → I) : Finset I := footprint (fun i => {i}) t

omit [Fintype I] [DecidableEq I] in
theorem mem_sources (t : Fin k → I) (j : I) : j ∈ sources t ↔ ∃ a, t a = j := by
  simp [sources,at_tuple,eq_comm]

omit [Fintype I] [DecidableEq I] in
theorem sources_size (t : Fin k → I) : (sources t).card ≤ k := by
  simpa [sources] using tuple_size (fun i : I => {i}) (k := 1) (by simp) t

omit [DecidableEq I] in
theorem all_tuples (f : I → ℝ) (k : ℕ) :
    (∑ t : Fin k → I, ∏ a, f (t a)) = (∑ i, f i)^k := by
  rw [← Fintype.prod_sum (fun _ : Fin k => f),prod_const,card_univ,Fintype.card_fin]

theorem touching_tuples (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (j : I) (n : ℕ) :
    (∑ t : Fin (n+1) → I with j ∈ sources t, ∏ a, f (t a)) ≤
      (n+1:ℝ) * (f j * (∑ i, f i)^n) := by
  let U := fun i : I => ({i} : Finset I)
  calc
    _ ≤ ∑ t : Fin (n+1) → I, ∑ a, ∏ l, focus U f j a l (t l) := by
      rw [sum_filter]
      refine sum_le_sum fun t _ => ?_
      have hn (a : Fin (n+1)) (_ : a ∈ univ) : 0 ≤ ∏ l, focus U f j a l (t l) :=
        prod_nonneg fun l _ => focus_nn U hf j a l _
      split
      next h =>
        obtain ⟨a,ha⟩ := (mem_sources t j).mp h
        refine le_trans ?_ (single_le_sum hn (mem_univ a))
        refine le_of_eq (prod_congr rfl fun l _ => ?_)
        by_cases he : l = a
        · subst l; simp [focus,U,ha]
        simp [focus,he]
      exact sum_nonneg hn
    _ = _ := by
      have he : through U f j = f j := by
        rw [through,sum_filter]
        simp [U]
      rw [sum_comm]
      simp only [focus_total,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

variable (P : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ)
  (hf : ∀ i a, 0 ≤ f i a) (hb : ∀ i a, f i a ≤ b) (hb₀ : 0 ≤ b)
  (hμ : averageLoad P f ≤ μ) (hr : μ + k*b ≤ r) (hr₀ : 0 ≤ r)
  {S : Finset I} {g : (∀ i, Ω i) → ℝ}

def tupleRisk (t : Fin k → I) := (independent P).mean fun x => ∏ a, f (t a) (x (t a))

include hf hb hb₀ hμ hr hr₀

theorem risk_sum : (∑ t : Fin k → I, tupleRisk P f t) ≤ r^k := by
  have h := weighted_power P f hf hb hb₀ hμ hr hr₀ (n := k) (S := ∅)
    (g := fun _ => 1) (by simp) (fun _ _ _ => rfl) (fun _ => zero_le_one)
  simp only [mean_const,one_mul] at h
  simp only [tupleRisk,← Law.sum]
  refine le_trans (Law.mono _ fun x => (all_tuples (fun i => f i (x i)) k).le) h

theorem risk_touch (hk : k = n+1) (j : I) :
    (∑ t : Fin (n+1) → I with j ∈ sources t, tupleRisk P f t) ≤
      (n+1:ℝ) * ((P j).mean (f j) * r^n) := by
  have hg : Depends (Ω := Ω) {j} (fun x => f j (x j)) :=
    fun _ _ he => congrArg (f j) (he _ (mem_singleton_self _))
  have h := weighted_power P f hf hb hb₀ hμ hr hr₀ (n := n) (S := {j})
    (by rw [card_singleton]; omega) hg (fun _ => hf _ _)
  rw [coordinate_mean] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n+1))
  simp only [tupleRisk,← Law.sum,← Law.scale]
  exact Law.mono _ fun x => touching_tuples (fun i => f i (x i)) (fun i => hf _ _) j n

end LinearCycles.ListChoice
end
