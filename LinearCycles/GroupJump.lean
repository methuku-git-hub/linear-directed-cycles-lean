module

public import LinearCycles.GroupDisclosure
public import LinearCycles.GuardRisk

/-! The conditional sum of the probabilities of configurations touching a disclosure, times a preceding bound for each configuration, controls its entire jump. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {J : ℕ → ι} {x : ∀ i, Ω i} {c₀ : ℝ} {A : Finset (I × V)}
variable {E : Experiment P V ρ δ N} {Z : Type} {z : ν} {F₀ D₂ J₀ r : ℕ}
namespace Collection.Groups
variable {F : Collection E I ν D K c₀ M} [Fintype ν] [Fintype Z] (G : Groups F Z)

def forecast (i : ι) (S : Finset ι) (y : ∀ i, Ω i) :=
  ∑ k ∈ G.usingAt i, (reveal P S y).mean (G.event k)

omit [Fintype Z] in
theorem after_group (hd : δ ≤ 1/10) (hj : J j ∉ past J j) (A : Finset (I × V))
    (x : ∀ i, Ω i) (a : Ω (J j)) (k : Z) :
    (∑ z ∈ G.members k, (F.tests A).term J z (j+1) (Function.update x (J j) a)) ≤
      G.subtotal J j x A k *
        (4*(reveal P (past J (j+1)) (Function.update x (J j) a)).mean (G.event k)) := by
  rw [subtotal,Finset.sum_mul]
  refine sum_le_sum fun z hz => ?_
  have he := F.ordinary_update hd (G.six z) hj A x a
  rw [G.law z,show G.index z = k from (mem_filter.mp hz).2] at he
  exact he

theorem all_after (hd : δ ≤ 1/10) (hj : J j ∉ past J j) (hb : 0 ≤ b)
    (hi : ∀ k ∈ G.usingAt (J j), G.subtotal J j x A k ≤ b)
    (a : Ω (J j))
    (hl : G.forecast (J j) (past J (j+1)) (Function.update x (J j) a) ≤ L) :
    ∑ z ∈ F.affected (J j), (F.tests A).term J z (j+1) (Function.update x (J j) a) ≤
      b * (4*L) := by
  rw [G.regroup]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4)) hb)
  unfold forecast
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun k hk => (G.after_group hd hj A x a k).trans ?_
  exact mul_le_mul_of_nonneg_right (hi k hk)
    (mul_nonneg (by norm_num) (Law.ge_zero _ (G.nonneg k)))

theorem group_jump (hd : δ ≤ 1/10) (hj : J j ∉ past J j) (hb : 0 ≤ b)
    (hi : ∀ k ∈ G.usingAt (J j), G.subtotal J j x A k ≤ b)
    (hl : ∀ a, G.forecast (J j) (past J (j+1)) (Function.update x (J j) a) ≤ L)
    (a : Ω (J j)) : ∑ z ∈ F.affected (J j), F.change A J j x a z ≤ 8*b*L :=
  (F.affected_change hj (fun a => G.all_after hd hj hb hi a (hl a)) a).trans_eq (by ring)

end Collection.Groups

end LinearCycles.Guards
end
