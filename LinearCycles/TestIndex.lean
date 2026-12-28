module

public import LinearCycles.Counted
public import LinearCycles.SampleLists
public import Mathlib.Data.Finset.Sum

/-! Tests on each incoming and outgoing list and on the two lists
specified by each admissible label. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}

abbrev Test (Z : Finset V) (A : Finset (Label V F)) := (↥Z ⊕ ↥A) × Bool

def places (l : Test Z A) := Sum.elim (fun i => {i.val}) (fun a => a.val.atSet) l.1

def nearTests (X : Digraph V) (r : ℕ) (Z : Finset V) (A : Finset (Label V F)) (v : V) :=
  univ.filter fun l : Test Z A => Near X (100*r) (places l) v

def unpack (l : Test Z A) : (V ⊕ Label V F) × Bool :=
  (l.1.map Subtype.val Subtype.val,l.2)

omit [Fintype V] in
theorem unpack_inj : Function.Injective (unpack (Z := Z) (A := A)) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ he
  cases i <;> cases j <;> simp [unpack] at he ⊢ <;> exact he

omit [Fintype V] in
theorem size_pos (hA : ∀ a ∈ A, a.atSet.Nonempty) (l : Test Z A) :
    0 < (places l).card := by
  rcases l with ⟨i|a,_⟩
  · simp [places]
  exact card_pos.mpr (hA _ a.property)

theorem local_count (ha : ∀ a ∈ A, Local X r a) (v : V) (n : ℕ) :
    ((nearTests X r Z A v).filter fun l => (places l).card = n).card ≤
      ((around X (100*r) v).card + (records X r F n v).card)*2 := by
  let R := records X r F n v
  let H := around X (100*r) v
  let Y := (H.disjSum R) ×ˢ (univ : Finset Bool)
  have he : Y.card = (H.card + R.card)*2 := by
    rw [card_product,card_disjSum,card_univ,Fintype.card_bool]
  rw [← he]
  refine card_le_card_of_injOn unpack ?_ unpack_inj.injOn
  intro l hl
  obtain ⟨hl,hs⟩ := mem_filter.mp hl
  have hn := (mem_filter.mp hl).2
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  rcases l with ⟨i|a,b⟩
  · apply inl_mem_disjSum.mpr
    obtain ⟨u,hu,h⟩ := hn
    have e : u = i.val := mem_singleton.mp hu
    exact mem_around.mpr (e ▸ reverse_underlying h)
  apply inr_mem_disjSum.mpr
  exact mem_filter.mpr ⟨mem_univ _,ha _ a.property,hs,hn⟩

theorem index_count {L : ℝ} (hL : 36 ≤ L)
    (hv : ∀ v, ((around X (100*r) v).card : ℝ) ≤ exp L)
    (ha : ∀ a ∈ A, Local X r a)
    (hc : ∀ n v, ((records X r F n v).card : ℝ) ≤ exp (5*L*n)) (v : V) (n : ℕ) :
    (((nearTests X r Z A v).filter fun l => (places l).card = n).card : ℝ) ≤ exp (6*L*n) := by
  by_cases hn : n = 0
  · have he : ((nearTests X r Z A v).filter fun l => (places l).card = n) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
      exact (size_pos (fun a h => (ha a h).inhabited) l).ne'
        ((mem_filter.mp hl).2.trans hn)
    simp [he,(exp_pos _).le]
  have hs : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₁ : exp L ≤ exp (5*L*n) := exp_le_exp.mpr (by nlinarith)
  have h₂ : 4 ≤ exp (L*n) := by nlinarith [add_one_le_exp (L*n)]
  refine le_trans (Nat.cast_le.mpr (local_count (Z := Z) ha v n)) ?_
  push_cast
  calc
    _ ≤ 4 * exp (5*L*n) := by linarith [hv v,h₁,hc n v]
    _ ≤ exp (L*n) * exp (5*L*n) := mul_le_mul_of_nonneg_right h₂ (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end LinearCycles.Tests
end
