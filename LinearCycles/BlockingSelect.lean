module

public import LinearCycles.BlockingLocal

/-! Select an unblocked candidate in each family. It suffices to bound single blocking probabilities and the row and column sums for a pair of independent draws. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

variable (P : ∀ i, Law (Ω i)) (B : ∀ i j, Ω j → Ω i → Prop)
    (hB : ∀ i q a, ¬ B i i q a)

variable {P B}

theorem Budget.select (h : Budget P B (n+1) b μ r M) (hB : ∀ i q a, ¬ B i i q a) :
    ∃ f : ∀ i, Ω i, (∀ i, (P i).mass (f i) ≠ 0) ∧ ∀ i j, ¬ B i j (f j) (f i) := by
  obtain ⟨x,hx,hx'⟩ := h.sample hB
  have hi (i : I) : ∃ a : Fin (n+1), ∀ j, ¬ blocked B i j (x j) (x i a) := by
    by_contra! he
    choose t ht using he
    exact hx' (i,t) ht
  choose a ha using hi
  refine ⟨fun i => x i (a i),fun i => ?_,fun i j hb => ha i j ⟨a j,hb⟩⟩
  have hh : (batch P (n+1) i).mass (x i) ≠ 0 := prod_ne_zero_iff.mp hx i (mem_univ _)
  change (∏ t, (P i).mass (x i t)) ≠ 0 at hh
  exact prod_ne_zero_iff.mp hh (a i) (mem_univ _)

def single (P : ∀ i, Law (Ω i)) (B : ∀ i j, Ω j → Ω i → Prop)
    (i j : I) (q : Ω j) := (P i).prob (B i j q)

def pair (P : ∀ i, Law (Ω i)) (B : ∀ i j, Ω j → Ω i → Prop) (i j : I) :=
  (P j).mean (single P B i j)

theorem union_bound {T A : Type} [Fintype T] [Fintype A] (q : Law T)
    (E : A → T → Prop) :
    q.prob (fun t => ∃ a, E a t) ≤ ∑ a, q.prob (E a) := by
  unfold Law.prob
  rw [← Law.sum]
  refine Law.mono _ fun t => ?_
  have hn (a : A) (_ : a ∈ (univ : Finset A)) : 0 ≤ (if E a t then (1:ℝ) else 0) := by
    split <;> norm_num
  dsimp only
  split
  next h =>
    obtain ⟨a,ha⟩ := h
    exact (ite_eq_left ha).symm.trans_le (single_le_sum hn (mem_univ a))
  exact sum_nonneg hn

variable (P B)

omit [Fintype I] [DecidableEq I] in
theorem load_bound (i j : I) (q : Fin k → Ω j) :
    load P B k i j q ≤ ∑ a, single P B i j (q a) :=
  union_bound (P i) (fun a => B i j (q a))

omit [Fintype I] [DecidableEq I] in
theorem mean_load_bound (i j : I) (k : ℕ) :
    (batch P k j).mean (load P B k i j) ≤ k * pair P B i j := by
  refine (Law.mono _ (load_bound P B i j)).trans_eq ?_
  rw [Law.sum]
  simp only [batch,coordinate_mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pair]

structure Estimates (P : ∀ i, Law (Ω i)) (B : ∀ i j, Ω j → Ω i → Prop)
    (b μ M : ℝ) : Prop where
  nn : 0 ≤ b
  uniform : ∀ i j a, single P B i j a ≤ b
  target : ∀ i, ∑ j, pair P B i j ≤ μ
  outside : ∀ j, ∑ i, pair P B i j ≤ M

variable {P B}

omit [DecidableEq I] in
theorem Estimates.budget (h : Estimates P B b μ M) (hr : 0 ≤ r)
    (hm : k*μ + k*(k*b) ≤ r) (hc : (k+1:ℝ) * (r^k + k*((k*M)*r^(k-1))) ≤ 1/48) :
    Budget P B k (k*b) (k*μ) r (k*M) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.nn,hr,hm,?_,?_,?_,hc⟩
  · intro i j u
    exact ((load_bound P B i j u).trans (sum_le_sum fun a _ => h.uniform _ _ _)).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  · intro i
    refine (sum_le_sum fun j _ => mean_load_bound P B i j k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.target i) (Nat.cast_nonneg _)
  intro j
  refine (sum_le_sum fun i _ => mean_load_bound P B i j k).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.outside j) (Nat.cast_nonneg _)

end LinearCycles.ListChoice
end
