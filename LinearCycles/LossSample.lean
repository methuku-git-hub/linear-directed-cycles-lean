module

public import LinearCycles.LossTest

/-! Joint selection with the tangent weights of every test, including pairs outside the local region, whose test is empty. -/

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
variable (hs : S.LossScale N K B₁ d)

def paid (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (N : ℕ) (p : ℝ) (H : Finset (I × I)) :=
  ∀ a, (∑ i ∈ Rejection.covered H, S.familyWeight D B W a i) ≤
    rejectionBudget N p (S.share D B W a)

theorem family_subset (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (a : V × V) (C : Finset I) :
    (∑ i ∈ C, S.familyWeight D B W a i) =
      ∑ q ∈ S.rows D a, if q.1 ∈ C then S.tangent D B W a q else 0 := by
  have hh := weighted_total (S.rows D a) (S.tangent D B W a)
    (fun i => if i ∈ C then (1:ℝ) else 0)
  simp only [ite_mul,one_mul,zero_mul] at hh
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at hh
  exact hh

omit [DecidableEq I] in
theorem far_empty [Fintype V] (hl : L.Located D N) (he : z ∉ L.nearby v)
    (S : Scheme V) : S.rows D (v,z) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  obtain ⟨_,_,hv,hz⟩ := mem_rows.mp hq
  exact he (hl.pair q.2 hv hz)

include hs in
theorem sample [Fintype V] [∀ i, Nonempty (Ω i)]
    (hg : S.Controlled N (trialRate N B₁) c M) (hk : goal N/2 ≤ phase N (trialRate N B₁) k)
    (ht : D.Pins T N) (hl : L.Located D N) (hd : D.Short N)
    (hpr : D.Principal T S.metric N (trialRate N B₁) (c*S.multiplier) S.fog k s)
    (ha : D.Trial s (trialRate N B₁))
    (hc : S.Affordable D (S.board N (trialRate N B₁) c M k Z) s.item N)
    (hp : PremiumCap D s T (trialRate N B₁) y τ N K) (hy : 0 ≤ y)
    (hρ : StrongCap D s (trialRate N (d/2+K)))
    (A F : I → (∀ i, Option (Ω i)) → ℝ)
    (hA : ∀ i ∈ s.waiting, CostControl ha.law N (trialRate N B₁) (L.scope (L.center i)) (A i))
    (hF : ∀ i ∈ s.waiting, CostControl ha.law N (trialRate N B₁) (L.scope (L.center i)) (F i)) :
    ∃ x H f, Drawn ha T N τ x H f ∧ D.SmallCharges s T N (trialRate N B₁) x ∧
      (∀ i ∈ s.waiting, costPass ha.law N (trialRate N B₁) (A i) x) ∧
      (∀ i ∈ s.waiting, costPass ha.law N (trialRate N B₁) (F i) x) ∧
      S.paid D (S.board N (trialRate N B₁) c M k Z) s.item N (trialRate N B₁) H := by
  let b := S.board N (trialRate N B₁) c M k Z
  obtain ⟨x,H,f,hx,he,h₁,h₂,hw⟩ := good_proposals hg.1 ht hpr hl hs.charge hd ha A F τ
    (fun v z => S.familyWeight D b s.item (v,z))
    (fun v z => rejectionBudget N (trialRate N B₁) (S.share D b s.item (v,z)))
    (fun _ _ => trialRate N (d/2)) hy hA hF
    (fun v z _ => hs.test hl ht (hg.admissible hk Z) (hg.floor hk Z) hc hp hρ (v,z))
  refine ⟨x,H,f,hx,he,h₁,h₂,?_⟩
  rintro ⟨v,z⟩
  by_cases hz : z ∈ L.nearby v
  · exact (hw _ _ hz).le
  rw [family_subset,far_empty hl hz,sum_empty]
  have hh := (share_range (hg.admissible hk Z)
    (show ∀ q, 0 ≤ s.item q from fun _ => s.nonneg _ _) S D (v,z)).1
  have hu := budget_min hs.charge.pos ha.pos hh
  exact hu.1.le.trans hu.2

end Scheme

end LinearCycles.ListChoice
end
