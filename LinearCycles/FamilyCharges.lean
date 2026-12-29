module

public import LinearCycles.FamilyTangent

/-! Tangent mass in a family is controlled by its site cap. The weighted sum of forbidden probabilities uses the maintained premium bound at the strong root. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}

def StrongCap (D : Lists I V Ω) (s : State I V Ω) (ρ : ℝ) :=
  ∀ i v, D.strong i v → D.site s i v ≤ ρ

def rootedWeight (D : Lists I V Ω) (W : Item Ω → ℝ) (w : I → ℝ) (v : V) :=
  ∑ q ∈ pairRows D (v,v), w q.1 * W q

def PremiumCap [Fintype V] (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ)
    (p y : ℝ) (τ : I → ℝ) (N K : ℕ) :=
  ∀ v, rootedWeight D s.item (D.premium T (p^4) y (priceScale N K) τ) v ≤ (N:ℝ)^(2*K)

theorem family_cap (hc : S.Affordable D B s.item N) (hB : B.Admissible) (hn : 0 < (N:ℝ))
    (hu : 1 ≤ B.unit*(N:ℝ)^12) (hρ : 0 ≤ ρ) (hs : StrongCap D s ρ) (a : V × V) (i : I) :
    S.familyWeight D B s.item a i ≤ S.inflation N * ρ := by
  have hi : 0 ≤ S.inflation N := by unfold inflation; positivity
  by_cases hw : S.familyWeight D B s.item a i = 0
  · rw [hw]; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((subtotal_site D s S a i).trans (hs i a.1 (family_live hw).1)) hi)
  rw [subtotal,Finset.mul_sum]
  exact sum_le_sum fun q hq => tangent_cap hc hB (fun _ => s.nonneg _ _) hn hu
    (mem_rows.mp (mem_filter.mp hq).1)

omit [DecidableEq I] in
theorem rows_in_root (S : Scheme V) (D : Lists I V Ω) (a : V × V) :
    S.rows D a ⊆ pairRows D (a.1,a.1) := by
  intro q hq
  obtain ⟨_,hs,hv,_⟩ := mem_rows.mp hq
  exact mem_filter.mpr ⟨mem_univ _,hs,hv,hv⟩

theorem chance_total [Fintype V] (ht : D.Pins T N) (hc : S.Affordable D B s.item N)
    (hB : B.Admissible) (hn : 0 < (N:ℝ)) (hu : 1 ≤ B.unit*(N:ℝ)^12)
    (hp : PremiumCap D s T p y τ N K) (a : V × V) :
    priceScale N K * (∑ i, D.chance T (p^4) y τ i * S.familyWeight D B s.item a i) ≤
      S.inflation N * (N:ℝ)^(2*K) := by
  have hi : 0 ≤ S.inflation N := by unfold inflation; positivity
  have hm : 0 ≤ priceScale N K := by unfold priceScale; positivity
  let f := D.premium T (p^4) y (priceScale N K) τ
  have hf (i) : 0 ≤ f i := zero_le_one.trans (ht.premium_range _ _ hm _ _).1
  have hx : (∑ q ∈ S.rows D a, f q.1 * s.item q) ≤ (N:ℝ)^(2*K) :=
    (sum_le_sum_of_subset_of_nonneg (S.rows_in_root D a)
      (fun q _ _ => mul_nonneg (hf q.1) (s.nonneg _ _))).trans (hp a.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hi)
  unfold familyWeight
  rw [weighted_total,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc,mul_left_comm (S.inflation N)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (tangent_cap hc hB (fun _ => s.nonneg _ _) hn hu (mem_rows.mp hq))
    (tangent_nn hB (fun _ => s.nonneg _ _) _ _ _ _) (hf _)

end Scheme

end LinearCycles.ListChoice
end
