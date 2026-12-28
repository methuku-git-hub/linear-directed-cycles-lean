module

public import LinearCycles.CountMoment

/-! An arbitrary choice of the set after seeing all trials costs a logarithm
of the number of choices per residue. Center at the size of the actual set. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

open Real
variable {A B : Type} [Fintype A] [Fintype B] {P : Law A}
variable {S : Finset ℕ} {f : A → ℕ → ℝ} {p K : ℝ} {l n : ℕ}

def residue (S : Finset ℕ) (l c : ℕ) := S.filter fun i => i%l = c

theorem residue_spaced (S : Finset ℕ) (l c : ℕ) : Spaced (residue S l c) l := by
  intro i hi j hj hij
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  have hi' := Nat.mod_add_div i l
  have hj' := Nat.mod_add_div j l
  have hh : i/l < j/l := lt_of_not_ge fun h => by
    have := Nat.mul_le_mul_left l h
    omega
  have hv := Nat.mul_le_mul_left l hh
  change l*(i/l+1) ≤ _ at hv
  rw [mul_add,mul_one] at hv
  omega

theorem choose_log [Nonempty B] (P : Law A) (u : B → A → ℝ) (k : A → B)
    (hk : 0 < K) (hu : ∀ b, P.mean (fun x => exp (u b x)) ≤ K) :
    P.mean (fun x => u (k x) x) ≤ log (Fintype.card B*K) := by
  apply mean_log P (by positivity)
  refine (P.mono (g := fun x => ∑ b, exp (u b x)) fun x =>
    single_le_sum (fun _ _ => (exp_pos _).le) (mem_univ (k x))).trans ?_
  rw [P.sum]
  exact (sum_le_sum fun b _ => hu b).trans_eq (by simp)

theorem adaptive_count [Nonempty B] (sets : B → Finset ℕ) (k : A → B)
    (hl : 0 < l) (hk : 0 < K) (hp : 0 ≤ p)
    (hf : ∀ x i, 0 ≤ f x i ∧ f x i ≤ 1) (hn : ∀ b, (sets b).card ≤ n)
    (h : ∀ b, ∀ T ⊆ sets b, Spaced T l →
      P.mean (fun x => ∏ i ∈ T, f x i) ≤ K*p^T.card) :
    P.mean (fun x => ∑ i ∈ sets (k x), f x i) ≤
      2*((n:ℝ)*p + l*log (Fintype.card B*K)) := by
  let u (c : ℕ) (b : B) (x : A) := ∑ i ∈ residue (sets b) l c, (f x i/2-p)
  have hh (c) : P.mean (fun x => u c (k x) x) ≤ log (Fintype.card B*K) := by
    refine choose_log P (u c) k hk (fun b => count_moment hk.le hp hf ?_)
    intro T ht
    exact h b T (ht.trans (filter_subset _ _)) (fun i hi j hj =>
      residue_spaced (sets b) l c i (ht hi) j (ht hj))
  have ht : P.mean (fun x => ∑ c ∈ range l, u c (k x) x) ≤ l*log (Fintype.card B*K) := by
    rw [P.sum]
    exact (sum_le_sum fun c _ => hh c).trans_eq (by simp)
  have hv : P.mean (fun x => (∑ i ∈ sets (k x), f x i)*(1/2) - n*p) ≤
      l*log (Fintype.card B*K) := by
    refine le_trans (P.mono fun x => ?_) ht
    have he := sum_fiberwise_of_maps_to (s := sets (k x)) (t := range l)
      (g := fun i => i % l) (fun i _ => mem_range.mpr (Nat.mod_lt _ hl))
      (fun i => f x i/2-p)
    unfold u residue
    rw [he,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul]
    have hn' : ((sets (k x)).card:ℝ) ≤ n := by exact_mod_cast hn _
    linarith [mul_le_mul_of_nonneg_right hn' hp]
  rw [P.minus,P.scale_right,P.mean_const] at hv
  linarith

end LinearCycles.Intervals
end
