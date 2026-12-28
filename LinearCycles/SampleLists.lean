module

public import LinearCycles.Survive

/-! One outcome and one choice of deletions for all the required lists.
All incidence bounds below refer to the original, independent sample. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] {Ω : J → Type} [∀ a, Fintype (Ω a)]
  (P : ∀ a, Law (Ω a)) (C : Bool → ∀ a, Ω a → Prop)
variable {I : Type} [Fintype I] (U : I → Finset J) (b : I → (∀ j, Ω j) → ℝ)
variable {K V : Type} [Fintype K] (M : K → Finset J) (T : K → ℝ)

def Light {J I : Type} [Fintype I] {Ω : J → Type} (U : I → Finset J)
    (b : I → (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) (a : I → ℝ) :=
  ∀ j, through U a j < 1 →
    (∑ i with j ∈ U i ∧ (∀ k ∈ U i, through U a k < 1), b i x) < 1

theorem sample_lists (hr : ∀ i, (U i).card ≤ 4)
    (hn : ∀ i x, 0 ≤ b i x) (hd : ∀ i, Depends (U i) (b i))
    (hμ : ∀ l c, expected P (C c) (M l) ≤ T l)
    (he : ∀ l, (∑ j ∈ M l, through U (fun i => (independent P).mean (b i)) j) ≤ T l/1000)
    (R : ℝ) (hR : 0 ≤ R) (L : K → Finset V) (N : V → Finset K)
    (hsep : ∀ i j, j ≠ i → (∀ v ∈ L i, j ∉ N v) →
      Disjoint (scope (M i) U) (scope (M j) U))
    (hs : ∀ i, 0 < (L i).card)
    (hN : ∀ v n, (((N v).filter (fun i => (L i).card = n)).card : ℝ) ≤ exp (R*n))
    (ht : ∀ l, 20000*(R+5)*(L l).card ≤ T l) :
    ∃ x : ∀ j, Ω j, ∃ a, Feasible U (fun i => b i x) a ∧ Light U b x a ∧
      ∀ l d, |((kept C (M l) U x a d).card : ℝ) - expected P (C d) (M l)| ≤ T l/20 := by
  let A := fun l => failure P C (M l) U b (T l)
  let H := fun l => scope (M l) U
  have hp (l : K) :
      (independent P).prob (A l) ≤ exp (-(R+5)*(L l).card) := by
    have hpos := hs l
    have ht₀ : 0 < T l := lt_of_lt_of_le (by positivity) (ht l)
    exact (list_prob P C (M l) U b hn hd ht₀ (hμ l) (he l)).trans
      (event_bound hR _ hpos (ht l))
  obtain ⟨x,hx⟩ := choice_by_size (fun i => (L i).card) P R hR A H
    (fun l => failure_local P C (M l) U b hd (T l)) L N hsep hs (fun _ => le_rfl) hN hp
  obtain ⟨a,ha,hj⟩ := delete U (fun i => b i x) (fun i => hn i x)
  exact ⟨x,a,ha,hj,fun l => after P C (M l) U b hr (hx l) ha⟩

omit [Fintype K] in
theorem incidence {q : J → ℝ}
    (hq : ∀ j, through U (fun i => (independent P).mean (b i)) j ≤ q j / 1000)
    (hl : ∀ l, (∑ j ∈ M l, q j) ≤ T l) (l : K) :
    (∑ j ∈ M l, through U (fun i => (independent P).mean (b i)) j) ≤ T l/1000 := by
  refine (sum_le_sum (s := M l) fun j _ => hq j).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hl l) (by norm_num)

end LinearCycles.Allocation
end
