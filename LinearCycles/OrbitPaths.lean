module

public import LinearCycles.PathBlend

/-! Stationary endpoint weights for a partial distribution of records, obtained by uniform translation. No normalization of the retained records is required. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Pieces Tests
namespace Paths
variable (X : Digraph V) (w : A → ℝ) (F G : A → V)

def translatedValue (u v : V) (z : Aut X × A) : ℝ :=
  if located X F z = u ∧ located X G z = v
  then Fintype.card V * (flat (Aut X)).mass z.1 * w z.2 else 0

def translates (u v : V) :=
  Fintype.card V * (flat (Aut X)).mean (fun g =>
    ∑ z, w z * if g • F z = u ∧ g • G z = v then 1 else 0)

theorem translated_sum (u v : V) :
    ∑ z, translatedValue X w F G u v z = translates X w F G u v := by
  rw [Fintype.sum_prod_type,translates,Law.mean,Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [translatedValue,located]
  by_cases h : g • F z = u ∧ g • G z = v <;> simp [h,mul_assoc]

theorem translates_sym : Sym X (translates X w F G) := by
  intro a u v
  let g : Aut X := ⟨a.toEquiv,a.map_arc⟩
  change translates X w F G (g • u) (g • v) = _
  unfold translates Law.mean
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  have he (x y : V) : g • x = g • y ↔ x = y := g.val.injective.eq_iff
  simp only [Equiv.coe_mulLeft,mul_smul,he,flat]

variable {X w F G}
variable (st : Stochastic X K) (hw : ∀ z, 0 ≤ w z)
    (h : ∀ u v, translates X w F G u v ≤ K u v)

def orbit (st : Stochastic X K) (hw : ∀ z, 0 ≤ w z)
    (h : ∀ u v, translates X w F G u v ≤ K u v) : Paths X K (Aut X × A) where
  st := st
  value := translatedValue X w F G
  nonneg u v z := by
    unfold translatedValue
    split
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((flat _).nonneg _)) (hw _)
    exact le_rfl
  cap u v := by rw [translated_sum]; exact h u v
  invariant g u v := by rw [translated_sum,translated_sum]; exact translates_sym X w F G g u v

theorem orbit_ends {z : Aut X × A} (hz : (orbit st hw h).value u v z ≠ 0) :
    located X F z = u ∧ located X G z = v ∧ w z.2 ≠ 0 := by
  change translatedValue X w F G u v z ≠ 0 at hz
  unfold translatedValue at hz
  split at hz
  next he => exact ⟨he.1,he.2,right_ne_zero_of_mul hz⟩
  contradiction

theorem orbit_bill (f : Aut X × A → ℝ) :
    (orbit st hw h).bill f =
      Fintype.card V * (flat (Aut X)).mean (fun g => ∑ z, w z * f (g,z)) := by
  have he (z : Aut X × A) : (∑ u, ∑ v, (orbit st hw h).value u v z * f z) =
      Fintype.card V * (flat (Aut X)).mass z.1 * w z.2 * f z := by
    simp [orbit,translatedValue,ite_mul,ite_and,sum_ite_irrel]
  rw [bill]
  unfold measure
  simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Aut X × A)))]
  simp_rw [he]
  rw [Fintype.sum_prod_type,Law.mean]
  simp only [Finset.mul_sum,mul_assoc]

end Paths

end LinearCycles.Sampling
end
