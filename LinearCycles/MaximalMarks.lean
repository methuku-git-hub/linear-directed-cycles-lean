module

public import LinearCycles.LastScale

/-! Select a maximal separated set of marks with labels in S. Each active visit is then charged to a mark window. The proof does not require finite ambient position or label types. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {A B : Finset (I × V)} {a : I} {m : I × V} {v : V}
variable {Q : Slots I V} {U₀ T : Finset I} {S : Finset V}

theorem Prices.restore (W : Prices Q D c₀) (hc : c₀ ≤ 2)
    (ha : Q.valid D A) : W.value ∅ ≤ 2^A.card * W.value A := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert m A hm ih =>
    have hs := subset_insert m A
    have hv : Q.valid D A := ⟨fun a ha' => ha.1 a (hs ha'), ha.2.restrict hs⟩
    have hu := ha.1 m (mem_insert_self _ _)
    have ht : m.1 ∈ Q.tested D A := by
      refine mem_filter.mpr ⟨hu.1,fun a ha' => ha.2 _ (mem_insert_self _ _) _ (hs ha') ?_⟩
      exact fun e => hm (e ▸ ha')
    have he := (W.compare A m.1 ht).trans (mul_le_mul_of_nonneg_right hc (W.nonneg _))
    rw [hu.2,Prod.mk.eta] at he
    rw [card_insert_of_notMem hm,pow_succ,mul_assoc]
    exact (ih hv).trans (mul_le_mul_of_nonneg_left he (by positivity))

def visitsIn (T : Finset I) (z : I → V) (S : Finset V) :=
  T.filter (fun a => z a ∈ S)

namespace Slots
variable (Q : Slots I V)

theorem maximal (hd : 1 ≤ D) (hu : Q.active ⊆ U₀) (S : Finset V) :
    ∃ A ⊆ U₀ ×ˢ S, Q.valid D A ∧
      visitsIn Q.active Q.label S ⊆ A.biUnion (fun m => Q.window D m.1) := by
  let P := (U₀ ×ˢ S).powerset.filter (Q.valid D)
  have hn : P.Nonempty := ⟨∅,by simp [P,valid,Apart]⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image P Finset.card hn
  obtain ⟨hs,hv⟩ := mem_filter.mp ha
  have hi := mem_powerset.mp hs
  refine ⟨A,hi,hv,fun a hap => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hap
  by_contra hh
  have he : a ∈ Q.tested D A := by
    refine mem_filter.mpr ⟨h₁,fun m hm => ?_⟩
    by_contra hx
    exact hh (mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨h₁,hx⟩⟩)
  have hp : insert (a,Q.label a) A ∈ P := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset (mem_product.mpr ⟨hu h₁,h₂⟩) hi),Q.extend hv he⟩
  exact (not_lt_of_ge (hmax _ hp)) (by rw [card_insert_of_notMem (Q.new_mark hd he)]; omega)

theorem cover_bound (hd : 1 ≤ D) (hu : Q.active ⊆ U₀) (hk : Q.bounded D K)
    (ht : (T \ Q.active).card ≤ 2*K) (S : Finset V) :
    ∃ A ⊆ U₀ ×ˢ S, Q.valid D A ∧ (visitsIn T Q.label S).card ≤ (A.card+2)*K := by
  obtain ⟨A,ha,hv,hc⟩ := Q.maximal hd hu S
  refine ⟨A,ha,hv,?_⟩
  have hi : visitsIn T Q.label S ⊆ (A.biUnion (fun m => Q.window D m.1)) ∪ (T \ Q.active) := by
    intro a hh
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
    by_cases he : a ∈ Q.active
    · exact mem_union_left _ (hc (mem_filter.mpr ⟨he,h₂⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨h₁,he⟩)
  refine (card_le_card hi).trans ((card_union_le _ _).trans ?_)
  rw [add_mul]
  refine Nat.add_le_add (card_biUnion_le.trans ?_) ht
  simpa using (sum_le_sum (s := A) fun m _ => hk m.1)

end Slots

end LinearCycles.Guards
end
