module

public import LinearCycles.PointGroup
public import LinearCycles.SupportedDisclosure

/-! Probability and locality for a collection of desired conclusions. An implication on the positive support suffices for transferring the probability bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable {S S' : Finset ι} {D H T : ℝ} {Q R : (∀ i, Ω i) → Prop} {I : Type}

theorem prob_on_support {A B : (∀ i, Ω i) → Prop}
    (h : ∀ x, (independent P).mass x ≠ 0 → (A x ↔ B x)) :
    (independent P).prob A = (independent P).prob B := by
  exact Law.congr _ (fun x hx => by simp only [h x hx])

structure Reliable (S : Finset ι) (H : ℝ) (Q : (∀ i, Ω i) → Prop) : Prop where
  reads : ReadsOn P S Q
  risk : (independent P).prob (fun x => ¬Q x) ≤ exp (-H)

namespace Reliable
variable {P}

theorem weaken (h : Reliable P S H Q) (hs : S ⊆ S') (hh : T ≤ H) : Reliable P S' T Q :=
  ⟨fun x y hx hy he => h.reads x y hx hy (fun i hi => he i (hs hi)),
    h.risk.trans (exp_le_exp.mpr (neg_le_neg hh))⟩

theorem congr (h : Reliable P S H Q)
    (he : ∀ x, (independent P).mass x ≠ 0 → (Q x ↔ R x)) : Reliable P S H R := by
  refine ⟨fun x y hx hy e => (he x hx).symm.trans ((h.reads x y hx hy e).trans (he y hy)),?_⟩
  exact (prob_on_support P (fun x hx => not_congr (he x hx))).symm.trans_le h.risk

theorem both (h : Reliable P S H Q) (g : Reliable P S H R) (ht : 1+T ≤ H) :
    Reliable P S T (fun x => Q x ∧ R x) := by
  refine ⟨fun x y hx hy e => and_congr (h.reads x y hx hy e) (g.reads x y hx hy e),?_⟩
  have he : (fun x => ¬ (Q x ∧ R x)) = (fun x => ¬Q x ∨ ¬R x) := by
    ext x; tauto
  rw [he]
  refine ((independent P).prob_union _ _).trans ((add_le_add h.risk g.risk).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem many (M : Finset I) (A : I → (∀ i, Ω i) → Prop)
    (h : ∀ i ∈ M, Reliable P S H (A i)) (hm : (M.card:ℝ) ≤ exp D) (ht : D+T ≤ H) :
    Reliable P S T (fun x => ∀ i ∈ M, A i x) := by
  refine ⟨fun x y hx hy e => forall_congr' fun i => forall_congr' fun hi =>
    (h i hi).reads _ _ hx hy e,?_⟩
  have he : (fun x => ¬ (∀ i ∈ M, A i x)) = (fun x => ∃ i ∈ M, ¬A i x) := by ext; simp
  rw [he]
  exact union_estimate _ M (fun i x => ¬A i x) (fun i hi => (h i hi).risk) hm ht

end Reliable

end LinearCycles.Law
end
