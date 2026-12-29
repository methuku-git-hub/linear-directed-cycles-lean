module

public import LinearCycles.RootWeight

/-! At one index sum over admissible roots in the support ball. The bound from visiting that root pays for the entire ball, leaving an exponential in the lower cutoff. -/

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
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
variable (ho : S.Ordered) (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q) (hl : l ≤ S.height)
    (hf : S.Fading D B W a) (hs : ∀ q, S.Separated D a l q (Q q))
    (hg : S.Growth D A)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem by_root (he : ∀ j ∈ outerAt R a k, j.1.1 ∉ E → c₁ j = 0) :
    (∑ j ∈ outerAt R a k, c₁ j) = ∑ z ∈ E, ∑ j ∈ outerRoot R a k z, c₁ j := by
  unfold outerRoot
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq]
  split
  · rfl
  next hz => exact he j hj hz

include ho hB hw hl hf hs hg
omit [DecidableEq I]
variable [Fintype V] (hv : S.Volume A)
include hv

theorem outer_layer (hk : 1 ≤ k) (hk' : k ≤ l) (v : V)
    (hc : ∀ q, ∀ j ∈ outerAt (Q q) a k, c₁ j ≤ 1)
    (he : ∀ q, ∀ j ∈ outerAt (Q q) a k, ¬ S.withinKey j v → c₁ j = 0) :
    (∑ q ∈ S.rows D a, S.tangent D B W a q * (∑ j ∈ outerAt (Q q) a k, c₁ j)) ≤
      A*k * discount l := by
  let E := S.vicinity v (4*k)
  have heq (q) : (∑ j ∈ outerAt (Q q) a k, c₁ j) =
      ∑ z ∈ E, ∑ j ∈ outerRoot (Q q) a k z, c₁ j := by
    refine by_root fun j hj hn => he q j hj (fun hz => hn ?_)
    have h' := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rwa [S.metric.symm v j.1.1,← h']
  simp_rw [heq,Finset.mul_sum (s := E)]
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => outer_charge ho hB hw hl hf hs hg hk hk' hv.wide hc z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hp : 0 < A := by linarith only [hg.large]
  have hh : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hd := discount_pos l
  have ht : (E.card:ℝ) ≤ exp (A*(4*k)) := hv.bound v _ (by linarith only [hh])
  refine (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ A*k * (discount l / exp (A*(4*k))))).trans_eq ?_
  field_simp

theorem outer_total (v : V)
    (hc : ∀ q, ∀ j ∈ outward (Q q) a, c₁ j ≤ 1)
    (he : ∀ q, ∀ j ∈ outward (Q q) a, ¬ S.withinKey j v → c₁ j = 0) :
    (∑ q ∈ S.rows D a, S.tangent D B W a q * (∑ j ∈ outward (Q q) a, c₁ j)) ≤
      A*(l:ℝ)^2 * discount l := by
  simp_rw [fun q => (hs q).outer_sum c₁,Finset.mul_sum (s := Icc 1 l)]
  rw [sum_comm]
  have hp : 0 < A := by linarith only [hg.large]
  refine le_trans (b := ∑ _k ∈ Icc 1 l, A*l * discount l) (sum_le_sum fun k hk => ?_) ?_
  · have hh := mem_Icc.mp hk
    refine (outer_layer ho hB hw hl hf hs hg hv hh.1 hh.2 v
      (fun q j hj => hc q j (mem_filter.mp hj).1)
      (fun q j hj => he q j (mem_filter.mp hj).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh.2) hp.le)
      (discount_pos _).le
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

end Scheme

end LinearCycles.ListChoice
end
