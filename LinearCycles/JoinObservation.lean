module

public import LinearCycles.JoinLoad
public import LinearCycles.PathProduct

/-! Decompose an arbitrary charge on adjacent records by fixing the first record. The unconditioned comparison is exactly the bill of the concatenated path law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {f g : A → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V} {e h k : Arc V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (hF : Frame X r K D τ m T E Z)
  (he : ∀ u j v, P.rejected u j v → T u j v = 0)
  (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
variable (F : A → A → ℝ) (hn : ∀ a b, 0 ≤ F a b)

def atRecord (a z : A) : ℝ := if z = a then 1 else 0

omit [Fintype A] in
theorem record_nn (a z : A) : 0 ≤ atRecord a z := by unfold atRecord; split <;> norm_num

theorem atom_measure (a : A) (u v : V) : P.measure (atRecord a) u v = P.value u v a := by
  simp [Paths.measure,atRecord,mul_ite]

def observe (z : V × A × A) := F z.2.1 z.2.2

theorem join_bill_eq :
    (P.join P).bill (observe F) = ∑ a, joinedBill P (atRecord a) (F a) := by
  unfold Paths.bill joinedBill
  simp_rw [atom_measure]
  have eq (u w : V) : (P.join P).measure (observe F) u w =
      ∑ v, ∑ a, P.value u v a * P.measure (F a) v w := by
    simp only [Paths.measure,Paths.join,Paths.joinValue,Fintype.sum_prod_type,observe,
      Finset.mul_sum,mul_assoc]
  simp_rw [eq]
  conv_lhs =>
    arg 2; ext u
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_lhs =>
    arg 2; ext u
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [Finset.sum_mul]; simp only [Finset.mul_sum]

def chargeJoin (Z : Finset V) (W : Kernel V) (T : Triple V) (e k : Arc V) (x : Draw X A) :=
  ∑ a, joinedLoad Z W T (atRecord a) (F a) e k x

omit [Fintype V] in
theorem charge_join_eq {x : Draw X A} {b c : A} (hd : e ≠ k)
    (hb : record Z W T (e,middleArc e k) x = some b)
    (hc : record Z W T (middleArc e k,k) x = some c) :
    chargeJoin F Z W T e k x = F b c := by
  simp [chargeJoin,joinedLoad,hd,load,hb,hc,Paths.extend,atRecord,ite_mul]

include hn in
omit [Fintype V] in
theorem charge_join_nonneg (e k : Arc V) (x : Draw X A) : 0 ≤ chargeJoin F Z W T e k x :=
  sum_nonneg fun a _ => joined_nonneg (record_nn a) (hn a) _ _ _

include hF he hn in
theorem charge_join_bound (a' : Rates p (joint T Z o)) :
    (∑ e ∈ Z ×ˢ Z, ∑ k ∈ Z ×ˢ Z,
       (independent (sample P a')).mean (chargeJoin F Z (arcWeight T Z o) T e k)) ≤
      4096*p^3*m^2 * (P.join P).bill (observe F) := by
  unfold chargeJoin
  simp_rw [Law.sum]
  conv_lhs =>
    arg 2; ext e
    rw [sum_comm]
  rw [sum_comm,join_bill_eq,Finset.mul_sum]
  exact sum_le_sum fun b _ => joined_estimate P hF he (record_nn b) (hn b) a'

end LinearCycles.Sampling
end
