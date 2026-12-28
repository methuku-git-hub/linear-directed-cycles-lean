module

public import LinearCycles.Exclusions

/-! The representative weights and eligible subsets in the cut covering lemma. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

def eligible (K : Kernel V) (D : ℝ) (R : Digraph V) (Z : Finset V) (a v : V) :=
  Z.filter fun j => ¬Excluded K D R a v j

def repWeight (K : Kernel V) (D : ℝ) (R : Digraph V) (a v : V) :=
  D * K a v / (20*reverseMass K D R v)

def follows (T : Triple V) (Z : Finset V) (e a j : V) :=
  left (share T Z) a j / mass T e

def precedes (T : Triple V) (Z : Finset V) (e a i : V) :=
  right (share T Z) i a / mass T e

theorem repWeight_sum {v : V} (hm : 99/100 ≤ reverseMass K D R v) :
    ∑ a ∈ reps K D R v, repWeight K D R a v = D/20 := by
  have h : 0 < reverseMass K D R v := by linarith
  unfold repWeight
  rw [← sum_div,← Finset.mul_sum]
  change D*reverseMass K D R v/(20*reverseMass K D R v) = _
  field_simp

theorem repWeight_pos (hk : Stochastic X K) (hd : 0 < D)
    {a v : V} (hm : 99/100 ≤ reverseMass K D R v) (ha : a ∈ reps K D R v) :
    0 < repWeight K D R a v := by
  have h := (mem_filter.mp ha).2.1
  have h₁ : 0 < K a v := lt_of_le_of_ne (hk.nonneg _ _) (Ne.symm h)
  have h₂ : 0 < reverseMass K D R v := by linarith
  unfold repWeight; positivity

theorem eligible_score (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6) {a v : V} (ha : a ∈ reps K D R v) :
    995/1000 ≤ score K Z B v (eligible K D R Z a v) := by
  obtain ⟨hne,hmiss⟩ := (mem_filter.mp ha).2
  have hh := (abs_le.mp (c.excluded a v hne)).2
  let J := eligible K D R Z a v
  have he : normAt (two K) (Z \ J) B v - missing K D R a v ≤ τ^2 := by
    have e : Z \ J = Z.filter fun j => Excluded K D R a v j := by
      ext; simp [J,eligible]; tauto
    rw [normAt,e,sum_filter]
    exact hh
  have hτ : τ^2 ≤ 1/10^6 := by nlinarith
  have hc := score_compl c hk (by linarith) v (S := J) (filter_subset _ _)
  have h' := (abs_le.mp (score_approx c hk hb (by linarith) v
    (show Z \ J ⊆ Z from sdiff_subset))).2
  change 995/1000 ≤ score K Z B v J
  linarith

theorem eligible_bound (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    (hd : 0 < D) (e : V) {a v j : V} (hm : 99/100 ≤ reverseMass K D R v)
    (hj : j ∈ eligible K D R Z a v) :
    repWeight K D R a v * probAt K Z B v j ≤ follows T Z e a j := by
  have he := (mem_filter.mp hj).2
  unfold Excluded at he
  push Not at he
  have hs' : τ ≤ 1/4 := by linarith
  have h₁ : 1/2 ≤ normAt (two K) Z B v := by nlinarith [(abs_le.mp (norm_bound c hk v)).1]
  have h₂ : 0 < reverseMass K D R v := by linarith
  have hq := (Q_stochastic hk).nonneg a j
  have h₃ := share_lower c h hk hb hp hs' a j he.1
  have h₄ := mass_positive h hs' e
  have h₅ := mass_le_one (Q_stochastic hk) h e
  have he' : D * K a v * two K v j ≤ 4 * Q K a j := by
    have h₆ := mul_le_mul_of_nonneg_left he.2 hd.le
    convert h₆ using 1
    · ring
    field_simp
  refine le_trans (b := B*Q K a j/2) ?_ ?_
  · rw [repWeight,probAt,div_mul_div_comm,div_le_iff₀
        (mul_pos (by positivity) (show 0 < normAt (two K) Z B v by linarith))]
    have h₆ : 8 ≤ 20 * reverseMass K D R v * normAt (two K) Z B v := by
      nlinarith [mul_le_mul hm h₁ (by norm_num) h₂.le]
    linarith [mul_le_mul_of_nonneg_left he' hb.le,
      mul_le_mul_of_nonneg_left h₆ (mul_nonneg hb.le hq)]
  rw [follows,le_div_iff₀ h₄]
  exact (mul_le_of_le_one_right (by positivity) h₅).trans h₃

end LinearCycles.Kernel
end
