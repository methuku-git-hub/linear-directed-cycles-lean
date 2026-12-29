module

public import LinearCycles.ProximityProduct

/-! A bulk visit in the proposal paying the weak charge is strong on that proposal. This gives the two-site estimate far from the family that receives the charge. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v z : V} {N : ℕ}
    {s : State I V Ω} {T : I → V → ℝ} {p : ℝ} {Λ : ∀ i, Law (Option (Ω i))}
    {x : Proposals Ω} {B C : V → ℝ} {θ u : ℝ} {q : Item Ω}
    {P : Law (Proposals Ω)}
variable {F : ∀ i, Option (Ω i) → ℝ} {a : Option (Ω i)} {e : ℝ}
variable [Fintype V]

omit [DecidableEq I] in
theorem weak_shared (ht : D.Pins T N) (Λ : ∀ i, Law (Option (Ω i))) (i : I) (v : V) :
    D.jointCharge Λ (D.weakPay T i) v ≤ ∑ z, T i z * D.jointLoad Λ v z := by
  simp only [jointLoad,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_le_sum fun j _ => ?_
  have he (a) : D.weakPay T i j a =
      ∑ z, if z ∈ D.offered j a then (if D.weakHit i j z then T i z else 0) else 0 := by
    simp only [weakPay,bill,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [he,Finset.mul_sum,Law.sum,Law.prob,← Law.scale]
  refine sum_le_sum fun z _ => (Λ j).mono fun a => ?_
  have hn := ht.nn i z
  by_cases hs : D.eitherStrong v z j a
  · simp only [hs,↓reduceIte,mul_one,seen]
    split_ifs <;> simp [hn]
  by_cases hv : v ∈ D.offered j a
  · by_cases hz : z ∈ D.offered j a
    · have hw : ¬ D.weakHit i j z := fun h => hs ⟨hv,hz,Or.inr (D.covers _ _ h.1)⟩
      simp [hw,hs]
    simp [hz,hs]
  simp [hs,hv,seen]

theorem weak_total (ht : D.Pins T N) (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ p)
    (hp : 0 ≤ p) (i : I) : ∑ l, (Λ l).mean (D.weakPay T i l) ≤ p * endCount N := by
  refine le_trans ?_ ((impact_bound (ht.nn i) hl).trans (mul_le_mul_of_nonneg_left (ht.row i) hp))
  rw [D.mean_impact]
  refine sum_le_sum fun l _ => (Λ l).mono fun a => ?_
  unfold weakPay bill offerValue
  refine sum_le_sum fun z _ => ?_
  split <;> [exact le_rfl; exact ht.nn _ _]

end Lists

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
open Filter
variable [Fintype V]
variable {g₂ : V → ℝ} {x₀ y₀ : V}
variable {q' : Item Ω}

namespace Smooth
variable (hi : S.Smooth D B W Λ T A N p θ)
include hi

theorem weak_remote (hd : ∀ z ∈ D.ends i, S.horizon < S.metric.dist v z) :
    D.jointCharge Λ (D.weakPay T i) v ≤ p * trialRate N 10 := by
  have hp := hi.intensity.trans hi.rate
  have ht := hi.intensity
  refine (weak_shared hi.pins Λ i v).trans (le_trans ?_ hi.remote)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi.pins.row i) (by unfold fog; positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : z ∈ D.ends i
  · rw [mul_comm (θ*_+_)]
    exact mul_le_mul_of_nonneg_left ((hi.pairs _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (hd z hz).le)) ht) le_rfl))
      (hi.pins.nn _ _)
  rw [hi.pins.outside i z hz,zero_mul,mul_zero]

theorem exposure_product (hn : EndArea A N) (hf : S.FewEnds D N) (q : Item Ω) (i : I) :
    (independent Λ).mean (fun x => D.tally (independent Λ) (S.listVector D B W q) x *
      D.exposure T i x) ≤ p * hitRate N := by
  have hp := hi.intensity.trans hi.rate
  have hl := fun v => (hi.load v).trans hi.rate
  have hh (l a) : 0 ≤ D.weakPay T i l a := hi.pins.bill_nn _ _ _ _
  have hu (v) : D.jointCharge Λ (D.weakPay T i) v ≤ 2*p*endCount N*pinPeak N := by
    have he : 0 ≤ endCount N * pinPeak N := by unfold endCount pinPeak; positivity
    refine (jointCharge_bound hl he (fun l a => hi.pins.per_target hi.short i (D.weakHit i) l a) v).trans ?_
    linarith only [mul_nonneg hp he]
  have hm := (weak_total hi.pins hl hp i).trans (mul_le_mul_of_nonneg_left hi.charge.end_count hp)
  have he := hi.proximity hn hf hh hm hu (fun v => hi.weak_remote (i := i) (v := v)) q
  unfold exposure
  linarith only [he,mul_nonneg hp (hitRate_nn N)]

end Smooth
end Scheme

end LinearCycles.ListChoice
end
