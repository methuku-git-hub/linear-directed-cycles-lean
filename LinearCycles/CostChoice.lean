module

public import LinearCycles.Avoidance

/-! Simultaneous local avoidance with a bound on the sum of costs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))
open DirectedCycles
variable {I : Type} (A : I → (∀ i, Ω i) → Prop) (S : I → Finset ι)
  (hs : ∀ i x y, Agree (S i) x y → (A i x ↔ A i y))

include hs in
theorem separate_cost (T : Finset I) (s : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (hf : Depends s f)
    (hd : ∀ i ∈ T, Disjoint s (S i)) :
    (independent P).keep A T f = (independent P).mean f * (independent P).miss A T := by
  have hg : Depends (T.biUnion S) (flag (Avoids A T)) := by
    intro x y h
    have he (i : I) (hi : i ∈ T) := hs i x y
      (fun j hj => h j (mem_biUnion.mpr ⟨i,hi,hj⟩))
    have h₁ : Avoids A T x ↔ Avoids A T y :=
      ⟨fun e i hi => mt (he i hi).mpr (e i hi),fun e i hi => mt (he i hi).mp (e i hi)⟩
    simp only [flag,h₁]
  have hh : Disjoint s (T.biUnion S) := by
    apply disjoint_left.mpr
    intro j hj h'
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp h'
    exact disjoint_left.mp (hd i hi) hj he
  have he := independent_mul P _ hf hg hh
  unfold flag at he
  simpa only [keep,mul_ite,mul_one,mul_zero,miss,prob] using he

include hs in
theorem cost_choice [Fintype I] (N : I → Finset I)
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (S i) (S j))
    (b : I → ℝ) (hb : ∀ i, b i ≤ 1/4) (hsum : ∀ i, ∑ j ∈ N i, b j ≤ 1/4)
    (hp : ∀ i, (independent P).prob (A i) ≤ b i)
    {α : Type} [Fintype α] (f : α → (∀ i, Ω i) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (L : α → Finset ι) (hl : ∀ i, Depends (L i) (f i)) (M : α → Finset I)
    (hm : ∀ i j, j ∉ M i → Disjoint (L i) (S j))
    (hs' : ∀ i, ∑ j ∈ M i, b j ≤ 1/4) :
    ∃ x, (independent P).mass x ≠ 0 ∧ (∀ j, ¬ A j x) ∧
      (∑ i, f i x) ≤ 2 * ∑ i, (independent P).mean (f i) := by
  let Q := independent P
  have hb₀ (i : I) : 0 ≤ b i := (Q.prob_range _).1.trans (hp i)
  have h (i : I) (T : Finset I) (hi : i ∉ T) (hd : Disjoint T (N i)) :
      Q.keep A T (flag (A i)) ≤ b i * Q.miss A T := by
    have hf' : Depends (S i) (flag (A i)) := by intro x y e; simp only [flag,hs i x y e]
    refine (separate_cost P A S hs T _ _ hf' (fun j hj =>
      hn i j (fun e => hi (e ▸ hj)) (disjoint_left.mp hd hj))).trans_le ?_
    exact mul_le_mul_of_nonneg_right (hp i) (Q.prob_range _).1
  have hh := condition_bound Q A N b hb₀ hsum h
  have hu (i : α) : Q.keep A univ (f i) ≤ 2 * Q.mean (f i) * Q.miss A univ := by
    let T := univ \ M i
    have ht : T ⊆ univ := subset_univ _
    apply (keep_sub Q A ht _ (hf i)).trans
    refine (separate_cost P A S hs T _ _ (hl i) (fun j hj =>
      hm i j (mem_sdiff.mp hj).2)).trans_le ?_
    have hx := half_mass Q A univ (M i) b hb₀ (hs' i) (fun J _ => hh J)
    exact (mul_le_mul_of_nonneg_left hx (Q.ge_zero (hf i))).trans_eq (by ring)
  obtain ⟨x,hx,he,hu'⟩ := small_cost Q A univ (mass_pos Q A b hb hh _) f hu
  exact ⟨x,hx,fun j => he j (mem_univ j),hu'⟩

end LinearCycles.Law
end
