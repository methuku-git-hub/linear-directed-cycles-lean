module

public import LinearCycles.Tags

/-! Bounding the number of labels near a given vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}

def choices (F : ℕ) := 4*((F+1)*(2*(F+1))+1)

def family (X : Digraph V) (r F : ℕ) (U : Finset V) :=
  univ.filter fun A : Label V F => A.atSet = U ∧ Local X r A

def records (X : Digraph V) (r F s : ℕ) (v : V) :=
  univ.filter fun A : Label V F =>
    Local X r A ∧ A.atSet.card = s ∧ Near X (100*r) A.atSet v

theorem family_card {F : ℕ} (hm : ∀ a, (around X (3*r) a).card ≤ F) (U : Finset V) :
    (family X r F U).card ≤ (choices F)^U.card := by
  let p := fun A : Label V F => fun a : ↥U => tag A a.val
  let S := Fintype.piFinset (fun a : ↥U => menu X r F a.val)
  have h : (family X r F U).card ≤ S.card := by
    refine card_le_card_of_injOn p ?_ ?_
    · intro A hA
      exact Fintype.mem_piFinset.mpr fun a => tag_allowed (mem_filter.mp hA).2.2 _
    intro A hA A' hA' he
    obtain ⟨ha,hl⟩ := (mem_filter.mp hA).2
    obtain ⟨ha',hl'⟩ := (mem_filter.mp hA').2
    exact tag_unique hl hl' (ha.trans ha'.symm) fun a ha₀ =>
      congrFun he (⟨a,ha ▸ ha₀⟩ : ↥U)
  apply h.trans
  unfold S
  rw [Fintype.card_piFinset]
  refine le_trans (b := ∏ _a : ↥U, choices F) ?_ (by simp)
  exact prod_le_prod fun a _ => tag_count F _ (hm _)

theorem count {m F : ℕ} (hm : ∀ v, (around X (100*r) v).card ≤ m)
    (hF : ∀ a, (around X (3*r) a).card ≤ F) (s : ℕ) (v : V) :
    (records X r F s v).card ≤ (m^2 * choices F)^s := by
  let Y := (locationSets X r s v).filter fun U => U.card = s
  have hs : records X r F s v ⊆ Y.biUnion (family X r F) := by
    intro A hA
    obtain ⟨hl,hn,hv⟩ := (mem_filter.mp hA).2
    exact mem_biUnion.mpr ⟨A.atSet,mem_filter.mpr ⟨loc_mem hl.linked hn v hv,hn⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,hl⟩⟩
  apply le_trans ((card_le_card hs).trans card_biUnion_le)
  refine le_trans (b := ∑ _U ∈ Y, (choices F)^s) ?_ ?_
  · apply sum_le_sum
    intro U hU
    exact (family_card hF U).trans_eq (by rw [(mem_filter.mp hU).2])
  rw [sum_const,smul_eq_mul,mul_pow,← pow_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (loc_bound hm s v))

open Real

theorem base_bound {F m : ℕ} {L : ℝ} (hL : 36 ≤ L)
    (hF : (F:ℝ) ≤ exp L) (hm : (m:ℝ) ≤ exp L) :
    ((m^2 * choices F : ℕ) : ℝ) ≤ exp (5*L) := by
  have he : 36 ≤ exp L := by linarith [add_one_le_exp L]
  have h₀ : 1 ≤ (exp L)^2 := one_le_pow₀ (by linarith)
  have h₁ : (F:ℝ)+1 ≤ 2*exp L := by linarith
  have h₂ : ((choices F):ℝ) ≤ 36*(exp L)^2 := by
    unfold choices
    push_cast
    nlinarith [pow_le_pow_left₀ (by positivity) h₁ 2]
  have h₃ : exp (5*L) = (exp L)^5 := by
    simpa using exp_nat_mul L 5
  rw [h₃,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) h₂
    (by positivity) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (sq_nonneg (exp L))) (sq_nonneg (exp L))).trans_eq (by ring)

theorem count_exp (ht : VertexTransitive X) (e : V) {L : ℝ} (hL : 36 ≤ L)
    (hv : ((around X (100*r) e).card : ℝ) ≤ exp L) (s : ℕ) (v : V) :
    ((records X r (around X (3*r) e).card s v).card : ℝ) ≤ exp (5*L*s) := by
  have he (k : ℕ) (a : V) : (around X k a).card ≤ (around X k e).card :=
    (ball_rows (underlying_vt ht) k a e).le
  have hf : (around X (3*r) e).card ≤ (around X (100*r) e).card :=
    card_le_card fun _ h => mem_around.mpr ((mem_around.mp h).mono (by omega))
  have hh := count (he (100*r)) (he (3*r)) s v
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_pow,mul_comm (5*L),exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (base_bound hL ((Nat.cast_le.mpr hf).trans hv) hv) s

end LinearCycles.Region
end
