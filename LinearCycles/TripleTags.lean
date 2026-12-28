module

public import LinearCycles.TagJoint

/-! Expected number of triples of specified marks in an interval at a split.
The tags are recorded on the letters immediately before their boundaries. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} [Fintype A] (P : Law A) {a b k n : ℕ} {f : List A → ℝ} {v : List A → ℝ} {ε p : ℝ}
variable {S : Finset ℕ} {d l : ℕ}

theorem singleton_avg (v : List A → ℝ) : avg P 1 v = P.mean (fun a => v [a]) := by
  unfold avg raw Law.independent Law.mean
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) A)
  intro x
  simp [Equiv.funUnique,List.ofFn_succ]

omit [Fintype A] in
def flag (B : A → Prop) (x : List A) : ℝ :=
  @ite ℝ (∃ a, x = [a] ∧ B a) (Classical.propDecidable _) 1 0

omit [Fintype A] in
theorem flag_nonneg (B : A → Prop) (x : List A) : 0 ≤ flag B x := by
  unfold flag; split <;> norm_num

theorem flag_avg (hf : ∀ x, x.length = 1 → f x = 1) (B : A → Prop) :
    avg P 1 (insertTest f (flag B)) = total P f 1 * P.prob B := by
  have hh (a : A) : weight f [a] = 1 := by
    rw [weight_factor _ (by simp),hf _ (by simp)]
    have he : (inside 0 1).erase (0,1) = ∅ := by
      ext i; simp only [mem_erase,mem_inside,notMem_empty,iff_false,Ne,Prod.ext_iff]; omega
    simp [strict,internal,he]
  rw [total,singleton_avg,singleton_avg]
  simp [insertTest,flag,hh,Law.prob]

def triples (B : A → Prop) (n : ℕ) (x : List A) :=
  ∑ S ∈ (range n).powersetCard 3, inspect (flag B) 1 0 S x

omit [Fintype A] in
theorem triples_nonneg (B : A → Prop) (n : ℕ) (x : List A) : 0 ≤ triples B n x :=
  sum_nonneg fun _ _ => inspect_nonneg (flag_nonneg _) _ _ _ _

theorem triples_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (h₁ : ∀ x, x.length = 1 → f x = 1)
    (he : ε ≤ 1/2) (hj : ∀ i < n, Joined P f ε i) (hk : 0 < k) (hk' : k < n)
    (B : A → Prop) :
    avg P n (fun x => strict f x * triples B n x) ≤
      ((n:ℝ)^3 * (4*P.prob B)^3) * total P f k * total P f (n-k) := by
  simp only [triples,Finset.mul_sum]
  rw [avg_sum P n _ (fun S x => strict f x * inspect (flag B) 1 0 S x)]
  calc
    _ ≤ ∑ _ ∈ (range n).powersetCard 3, (4*P.prob B)^3 * total P f k * total P f (n-k) := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨ha,hb⟩ := mem_powersetCard.mp hS
      have hh := strict_joint P hf he hj hk hk' (P.prob_range B).1 (flag_nonneg B)
        (flag_avg P h₁ B).le (S := S) (fun i hi => mem_range.mp (ha hi))
      rwa [hb] at hh
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_range,← mul_assoc,← mul_assoc]
      have hn := (P.prob_range B).1
      have ht := total_nonneg P hf
      have hl : (n.choose 3 : ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow n 3
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (by positivity)) (ht _)) (ht _)

end LinearCycles.Intervals
end
