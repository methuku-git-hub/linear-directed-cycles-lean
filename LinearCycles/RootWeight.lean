module

public import LinearCycles.RemoteWeight

/-! A per-list bound at a remote root is multiplied by the tangent weight of just the lists through that root. Apply this to unit masses and to one class of keys. -/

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

include ho hB hw hl hf
omit [DecidableEq I]

theorem weighted_root (hk : k ≤ l) (ha : 16*A ≤ S.width) (hc : 0 ≤ C)
    (hu : ∀ q, r₁ q ≤ C) (hr : ∀ q, r₁ q ≠ 0 → z ∈ D.foot q ∧ S.remote a l k z) :
    (∑ q ∈ S.rows D a, S.tangent D B W a q * r₁ q) ≤ C * (discount l / exp (A*(4*k))) := by
  by_cases he : S.remote a l k z
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.remote_weight ho ha hl hk he) hc)
    rw [visiting,Finset.mul_sum,sum_filter]
    refine sum_le_sum fun q _ => ?_
    split
    · rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hu q) (tangent_nn hB hw S D a q)
    next hj =>
      have hh : r₁ q = 0 := Classical.byContradiction fun hn => hj (hr q hn).1
      rw [hh,mul_zero]
  rw [sum_eq_zero]
  · exact mul_nonneg hc (div_nonneg (discount_pos _).le (exp_pos _).le)
  intro q _
  have hh : r₁ q = 0 := Classical.byContradiction fun hn => he (hr q hn).2
  rw [hh,mul_zero]

include hs

theorem point_charge (v : V) :
    (∑ q ∈ S.rows D a, S.tangent D B W a q * (∑ z ∈ (Q q).sites, Lists.point z v)) ≤ discount l := by
  have hu (q) : ∑ z ∈ (Q q).sites, Lists.point z v ≤ 1 := by
    simp only [Lists.point,sum_ite_eq]
    split <;> norm_num
  have hh := weighted_root (A := 0) (z := v) ho hB hw hl hf
    (Nat.zero_le l) (by simp) zero_le_one hu
  simp only [zero_mul,exp_zero,div_one,one_mul] at hh
  refine hh fun q he => (hs q).sites v ?_
  by_contra hv
  exact he (by simp [Lists.point,hv])

include hg in
theorem outer_charge (hk : 1 ≤ k) (hk' : k ≤ l) (ha : 16*A ≤ S.width)
    (hc : ∀ q, ∀ j ∈ outerAt (Q q) a k, c₁ j ≤ 1) (z : V) :
    (∑ q ∈ S.rows D a, S.tangent D B W a q * (∑ j ∈ outerRoot (Q q) a k z, c₁ j)) ≤
      A*k * (discount l / exp (A*(4*k))) := by
  have hp : 0 < A := by linarith only [hg.large]
  refine weighted_root (z := z) ho hB hw hl hf hk' ha (by positivity) (fun q => ?_) ?_
  · refine le_trans (sum_le_sum (fun j hj => hc q j (mem_filter.mp hj).1)) ?_
    simpa using (hs q).outer_count hg hk z
  intro q hh
  obtain ⟨j,hj,_⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  rw [← he]
  exact ⟨((hs q).outer_root hj).1,((hs q).outer_root hj).2.1⟩

end Scheme

end LinearCycles.ListChoice
end
