module

public import LinearCycles.ExpectedCost
public import LinearCycles.CommonFuture

/-! The expected cost of an ordered intersection is bounded by the
scalar product of two visit profiles. Only disjoint turns use independence. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable [∀ e, Fintype (Ω e)] (P : ∀ e, Law (Ω e))
variable (C : Bool → ∀ e, Ω e → Prop)
  (y : (∀ e, Ω e) → Arc V → V)
  (s : (∀ e, Ω e) → Arc V → Arc V → Set V)

def miss (X : Digraph V) (Z : Finset V) (W : Kernel V) (q : Turn V)
    (x : ∀ e, Ω e) : ℝ :=
  if live C Z W x q ∧ failed X (y x) (s x) q then 1 else 0

def visit (Z : Finset V) (W : Kernel V) (q : Turn V) (v : V) (x : ∀ e, Ω e) : ℝ :=
  if live C Z W x q ∧ v ∈ s x q.1 q.2 then 1 else 0

def misses (X : Digraph V) (Z : Finset V) (W : Kernel V) (q : Turn V) :=
  (independent P).mean (miss C y s X Z W q)

def visits (Z : Finset V) (W : Kernel V) (q : Turn V) (v : V) :=
  (independent P).mean (visit C s Z W q v)

omit [Fintype V] [∀ e, Fintype (Ω e)] in
theorem visit_nonneg (q : Turn V) (v : V) (x : ∀ e, Ω e) :
    0 ≤ visit C s Z W q v x := by unfold visit; split <;> norm_num

theorem visits_nonneg (q : Turn V) (v : V) :
    0 ≤ visits P C s Z W q v := Law.ge_zero _ (visit_nonneg C s q v)

theorem misses_nonneg (q : Turn V) :
    0 ≤ misses P C y s X Z W q := by
  apply Law.ge_zero
  intro x
  unfold miss
  split <;> norm_num

omit [Fintype V] [∀ e, Fintype (Ω e)] in
theorem visit_local (hw : LocalWalk y s X r) (q : Turn V) (v : V) :
    Depends (ends q) (visit C s Z W q v) := by
  intro x x' h
  have h₁ := h q.1 ((ends_pair q _).mpr (Or.inl rfl))
  have h₂ := h q.2 ((ends_pair q _).mpr (Or.inr rfl))
  have he : (live C Z W x q ∧ v ∈ s x q.1 q.2) ↔ (live C Z W x' q ∧ v ∈ s x' q.1 q.2) := by
    simp only [live,h₁,h₂,hw.sites x x' _ _ h₁ h₂]
  rw [visit,visit]
  split
  next h => rw [ite_eq_left (he.mp h)]
  next h => rw [ite_eq_right (mt he.mpr h)]

omit [Fintype V] [∀ e, Fintype (Ω e)] in
theorem meet_disjoint {q z : Turn V} {x : ∀ e, Ω e} (h : meets (s x) q z) :
    Disjoint (ends q) (ends z) := by
  obtain ⟨a,b,c,d,_⟩ := h
  refine disjoint_left.mpr fun e he he' => ?_
  rcases (ends_pair q e).mp he with rfl|rfl
  · exact ((ends_pair _ _).mp he').elim a c
  exact ((ends_pair _ _).mp he').elim b d

theorem mean_single {d : ℝ} (hd : 0 < d) (q : Turn V) :
    (independent P).mean (charge C y s X r Z W d (.inl q)) ≤
      10^6 / d * misses P C y s X Z W q := by
  rw [misses,← scale]
  apply Law.mono
  intro x
  simp only [charge,prices,miss]
  split <;> split <;> simp
  positivity

theorem mean_double (hw : LocalWalk y s X r) {d : ℝ} (hd : 0 < d) (q z : Turn V) :
    (independent P).mean (charge C y s X r Z W d (.inr (q,z))) ≤
      productCost (10^12/d^2) (visits P C s Z W) q z := by
  by_cases h : Disjoint (ends q) (ends z)
  · simp only [productCost,visits,← independent_mul P _ (visit_local C y s hw q _)
      (visit_local C y s hw z _) h,← Law.sum,← Law.scale]
    apply Law.mono
    intro x
    have hb (v : V) (_ : v ∈ univ) :=
      mul_nonneg (visit_nonneg (Z := Z) (W := W) C s q v x) (visit_nonneg C s z v x (Z := Z) (W := W))
    have hh := mul_nonneg (by positivity : 0 ≤ 10^12/d^2) (sum_nonneg hb)
    rw [charge,prices]
    split
    · split
      next hj =>
        obtain ⟨hq,hz,_,_,_,_,v,hv,hv'⟩ := hj
        have hs := single_le_sum hb (mem_univ v)
        rw [visit,ite_eq_left ⟨hq,hv⟩,visit,ite_eq_left ⟨hz,hv'⟩,mul_one] at hs
        exact le_mul_of_one_le_right (by positivity) hs
      exact hh
    exact hh
  apply le_trans (b := 0) _ (prod_nonneg (by positivity) (visits_nonneg P C s) q z)
  rw [← (independent P).mean_const 0]
  apply Law.mono
  intro x
  have hx : ¬meets (s x) q z := fun h' => h (meet_disjoint s h')
  simp [charge,prices,hx]

end LinearCycles.Tests
end
