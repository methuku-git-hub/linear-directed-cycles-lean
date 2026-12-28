module

public import LinearCycles.Join
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Enumerating an Euler tour in cyclic order. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]

theorem cyclic_order (hE : 2 ≤ Fintype.card E) (τ : Perm E) (h : ∀ i j, τ.SameCycle i j) :
    ∃ e : Fin (Fintype.card E) ≃ E, ∀ i, e (finRotate _ i) = τ (e i) := by
  have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp hE
  have : NeZero (Fintype.card E) := ⟨by omega⟩
  have hm (i : E) : τ i ≠ i := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact fun he => hj ((h i j).eq_of_left he).symm
  let x : E := Classical.arbitrary E
  have hc : τ.IsCycle := ⟨x,hm x,fun {y} _ => h x y⟩
  have ho : orderOf τ = Fintype.card E := by
    have hs : τ.support = univ := eq_univ_of_forall fun i => Perm.mem_support.mpr (hm i)
    rw [hc.orderOf,hs,card_univ]
  let f := fun i : Fin (Fintype.card E) => (τ ^ (i:ℕ)) x
  have hf : Function.Surjective f := by
    intro i
    obtain ⟨k,hk,e⟩ := (h x i).exists_pow_eq'
    exact ⟨⟨k,ho ▸ hk⟩,e⟩
  let e := Equiv.ofBijective f (Fintype.bijective_iff_surjective_and_card f |>.mpr ⟨hf,by simp⟩)
  refine ⟨e,fun i => ?_⟩
  change (τ ^ (finRotate _ i).val) x = τ ((τ ^ i.val) x)
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hE,
    ← Perm.mul_apply,← pow_succ']
  by_cases ha : i.val+1 < Fintype.card E
  · rw [Nat.mod_eq_of_lt ha]
  have he : i.val+1 = Fintype.card E := by omega
  rw [he,Nat.mod_self,pow_zero,← ho,pow_orderOf_eq_one]

theorem euler {V : Type} (src dst : E → V) (hE : 2 ≤ Fintype.card E)
    (π : Perm E) (hπ : ∀ i, src (π i) = dst i) (hc : Crosses src dst) :
    ∃ e : Fin (Fintype.card E) ≃ E,
      ∀ i, src (e (finRotate _ i)) = dst (e i) ∧ Near src 2 (π (e i)) (e (finRotate _ i)) := by
  obtain ⟨τ,ht,h⟩ := join src dst π hπ hc
  obtain ⟨e,he⟩ := cyclic_order hE τ h
  refine ⟨e,fun i => ?_⟩
  rw [he]
  exact ⟨(ht (e i)).1.symm.trans (hπ (e i)),ht (e i)⟩

end LinearCycles.Tour
end
