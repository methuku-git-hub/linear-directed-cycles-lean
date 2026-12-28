module

public import LinearCycles.CommonFuture
public import DirectedCycles.LocalLemma

/-! Local choice for arbitrary independent finite variables. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))
open DirectedCycles

variable {κ : Type} [DecidableEq κ] (A : κ → (∀ i, Ω i) → Prop)

def flag {α : Type} (E : α → Prop) (x : α) : ℝ := if E x then 1 else 0

omit [DecidableEq κ] in
theorem avoid_single (i : κ) :
    1 - avoidProbability (independent P).mass A {i} = (independent P).prob (A i) := by
  have e : Avoids A {i} = fun x => ¬ A i x := by funext x; simp [Avoids]
  have h := (independent P).prob_compl (A i)
  rw [← e,prob_sum] at h
  change avoidProbability (independent P).mass A {i} = _ at h
  linarith

theorem avoid_diff (i : κ) (J : Finset κ) :
    avoidProbability (independent P).mass A J -
      avoidProbability (independent P).mass A (insert i J) =
    (independent P).mean (fun x => flag (A i) x * flag (Avoids A J) x) := by
  unfold avoidProbability mean
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have e : Avoids A (insert i J) x ↔ ¬ A i x ∧ Avoids A J x := by simp [Avoids]
  by_cases a : A i x <;> by_cases b : Avoids A J x <;> simp [e,flag,a,b]

/-- Dependence is checked directly on the stated coordinate sets. -/
theorem local_choice [Fintype κ] (S : κ → Finset ι) (N : κ → Finset κ)
    (hs : ∀ i x y, Agree (S i) x y → (A i x ↔ A i y))
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (S i) (S j))
    (d : κ → ℝ) (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, d i < 1)
    (hp : ∀ i, (independent P).prob (A i) ≤ d i * ∏ j ∈ N i, (1 - d j)) :
    ∃ x, ∀ i, ¬ A i x := by
  have hi (i : κ) (J : Finset κ) (ho : i ∉ J) (hj : Disjoint J (N i)) :
      avoidProbability (independent P).mass A J -
        avoidProbability (independent P).mass A (insert i J) =
      (1 - avoidProbability (independent P).mass A {i}) *
        avoidProbability (independent P).mass A J := by
    have hs₁ : Depends (S i) (flag (A i)) := by
      intro x y h; simp only [flag,hs i x y h]
    have hs₂ : Depends (J.biUnion S) (flag (Avoids A J)) := by
      intro x y h
      have he (k : κ) (hk : k ∈ J) := hs k x y
        (fun t ht => h t (mem_biUnion.mpr ⟨k,hk,ht⟩))
      have h₁ : Avoids A J x ↔ Avoids A J y :=
        ⟨fun e k hk => mt (he k hk).mpr (e k hk),fun e k hk => mt (he k hk).mp (e k hk)⟩
      simp only [flag,h₁]
    have hh : Disjoint (S i) (J.biUnion S) := by
      apply disjoint_left.mpr
      intro t ht ht'
      obtain ⟨k,hk,he⟩ := mem_biUnion.mp ht'
      exact disjoint_left.mp (hn i k (fun e => ho (e ▸ hk)) (disjoint_left.mp hj hk)) ht he
    rw [avoid_diff,avoid_single,independent_mul P _ hs₁ hs₂ hh]
    have he : avoidProbability (independent P).mass A J = (independent P).prob (Avoids A J) :=
      ((independent P).prob_sum _).symm
    rw [he]; rfl
  have hh := finite_asymmetric_local_lemma (independent P).mass A N d
    (independent P).nonneg (independent P).norm hi hd hd'
    (fun i => by rw [avoid_single]; exact hp i) univ
  obtain ⟨x,hx⟩ := exists_avoiding_outcome_of_positive _ A _ hh
  exact ⟨x,fun i => hx _ (mem_univ i)⟩

theorem local_choice_uniform [Fintype κ] (S : κ → Finset ι) (N : κ → Finset κ)
    (hs : ∀ i x y, Agree (S i) x y → (A i x ↔ A i y))
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (S i) (S j))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/48) (h2 : ∀ i, (N i).card * p ≤ 1/4)
    (hp : ∀ i, (independent P).prob (A i) ≤ p) :
    ∃ x, ∀ i, ¬ A i x := by
  obtain ⟨hx,hh⟩ := local_lemma_weight_condition (fun _ => p) N (fun _ => h0)
    (fun _ => h1) (by simpa using h2)
  exact local_choice P A S N hs hn (fun _ => 2*p) (fun i => (hx i).1) (fun i => (hx i).2)
    (fun i => (hp i).trans (hh i))

end LinearCycles.Law
end
