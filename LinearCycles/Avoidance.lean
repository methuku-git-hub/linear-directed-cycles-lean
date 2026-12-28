module

public import LinearCycles.Local

/-! The additional-event estimate for finite product spaces. This
version also controls the mean of a nonnegative local function. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open Finset DirectedCycles
open scoped Classical

variable {Ω I : Type} [Fintype Ω] (P : Law Ω) (A : I → Ω → Prop)

def keep (J : Finset I) (f : Ω → ℝ) :=
  P.mean fun x => if Avoids A J x then f x else 0

def miss (J : Finset I) := P.prob (Avoids A J)

theorem keep_sub {J T : Finset I} (h : T ⊆ J) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    P.keep A J f ≤ P.keep A T f := by
  apply P.mono
  intro x
  by_cases hj : Avoids A J x
  · have ht : Avoids A T x := fun j he => hj j (h he)
    simp [hj,ht]
  rw [ite_eq_right hj]
  split <;> simp [hf]

theorem subtract (T J S : Finset I) (he : J = S ∪ T) :
    P.miss A T ≤ P.miss A J + ∑ i ∈ S, P.keep A T (flag (A i)) := by
  unfold miss prob keep
  rw [← P.sum,← P.plus]
  apply P.mono
  intro x
  have hn (i : I) (_ : i ∈ S) :
      0 ≤ if Avoids A T x then flag (A i) x else 0 := by
    unfold flag; split_ifs <;> norm_num
  by_cases h : ∃ i ∈ S, A i x
  · obtain ⟨i,hi,hx⟩ := h
    exact (show (if Avoids A T x then (1:ℝ) else 0) ≤
      (if Avoids A J x then (1:ℝ) else 0) +
        (if Avoids A T x then flag (A i) x else 0) by
          simp only [flag,ite_eq_left hx]; split_ifs <;> norm_num).trans
        (add_le_add (le_refl _) (single_le_sum hn hi))
  have hx : Avoids A J x ↔ Avoids A T x := by
    subst J
    exact ⟨fun hh i hi => hh i (mem_union_right _ hi),
      fun hh i hi => (mem_union.mp hi).elim (fun e a => h ⟨i,e,a⟩) (hh i)⟩
  rw [hx]
  exact le_add_of_nonneg_right (sum_nonneg hn)

theorem half_mass (J N : Finset I) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hn : ∑ i ∈ N, b i ≤ 1/4)
    (h : ∀ T ⊂ J, ∀ i ∉ T, P.keep A T (flag (A i)) ≤ 2*b i*P.miss A T) :
    P.miss A (J \ N) ≤ 2 * P.miss A J := by
  let T := J \ N
  let S := J ∩ N
  have he : J = S ∪ T := by ext; simp [S,T]; tauto
  have hu : ∑ i ∈ S, P.keep A T (flag (A i)) ≤
      2 * (∑ i ∈ S, b i) * P.miss A T := by
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' : i ∉ T := fun h => (mem_sdiff.mp h).2 (mem_inter.mp hi).2
    exact h T ⟨sdiff_subset,fun h' => hi' (h' (mem_inter.mp hi).1)⟩ i hi'
  have hc := (sum_le_sum_of_subset_of_nonneg (show S ⊆ N from inter_subset_right)
    (fun j _ _ => hb j)).trans hn
  have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ P.miss A T from (P.prob_range _).1)
  change P.miss A T ≤ _
  linarith [subtract P A T J S he]

theorem condition_bound (N : I → Finset I) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hn : ∀ i, ∑ j ∈ N i, b j ≤ 1/4)
    (hp : ∀ i T, i ∉ T → Disjoint T (N i) →
      P.keep A T (flag (A i)) ≤ b i * P.miss A T)
    (J : Finset I) (i : I) (hi : i ∉ J) :
    P.keep A J (flag (A i)) ≤ 2 * b i * P.miss A J := by
  revert i
  refine Finset.strongInductionOn J ?_
  intro J ih i hi
  let T := J \ N i
  have hT : T ⊆ J := sdiff_subset
  have hd : Disjoint T (N i) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have hj := half_mass P A J (N i) b hb (hn i) ih
  refine (keep_sub P A hT _ (fun x => by unfold flag; split <;> norm_num)).trans ?_
  have hh := hp i T (fun e => hi (hT e)) hd
  exact hh.trans ((mul_le_mul_of_nonneg_left hj (hb i)).trans_eq (by ring))

theorem mass_pos (b : I → ℝ) (hb : ∀ i, b i ≤ 1/4)
    (he : ∀ J, ∀ i ∉ J, P.keep A J (flag (A i)) ≤ 2*b i*P.miss A J)
    (J : Finset I) : 0 < P.miss A J := by
  induction J using Finset.induction_on with
  | empty => simp [miss,prob,Avoids]
  | @insert i J hi ih =>
    have hh := subtract P A J (insert i J) {i} (by simp)
    rw [sum_singleton] at hh
    linarith [he J i hi,mul_le_mul_of_nonneg_right (hb i) ih.le]

theorem attainable (f : Ω → ℝ) : ∃ x, P.mass x ≠ 0 ∧ f x ≤ P.mean f := by
  have hh : ∃ x, 0 < P.mass x := by
    by_contra! h
    have hc := sum_nonpos (s := univ) (fun i _ => h i)
    rw [P.norm] at hc
    norm_num at hc
  by_contra! hn
  have hx : P.mean (fun _ => P.mean f) < P.mean f := by
    apply sum_lt_sum
    · intro i _
      by_cases e : P.mass i = 0
      · simp [e]
      exact mul_le_mul_of_nonneg_left (hn i e).le (P.nonneg i)
    obtain ⟨x,h⟩ := hh
    exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left (hn x h.ne') h⟩
  simp at hx

theorem small_cost {α : Type} [Fintype α] (J : Finset I) (h : 0 < P.miss A J)
    (f : α → Ω → ℝ)
    (he : ∀ i, P.keep A J (f i) ≤ 2 * P.mean (f i) * P.miss A J) :
    ∃ x, P.mass x ≠ 0 ∧ Avoids A J x ∧ (∑ i, f i x) ≤ 2 * ∑ i, P.mean (f i) := by
  unfold miss at h
  let Q := P.conditioned (Avoids A J) h
  obtain ⟨x,hx,hf⟩ := Q.attainable (fun y => ∑ i, f i y)
  have ha : Avoids A J x := by
    by_contra hn
    exact hx (by simp [Q,conditioned,hn])
  refine ⟨x,fun e => hx (by simp [Q,conditioned,e]),ha,hf.trans ?_⟩
  rw [Q.sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold Q
  rw [mean_conditioned,div_le_iff₀ h]
  exact he i

end LinearCycles.Law
end
