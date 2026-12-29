module

public import LinearCycles.OuterMass

/-! Combine same-root and other-root charges using the tangent weights, whose total is at most one. -/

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
theorem key_partition (R : Retained V) (a : V × V) (f : Key V → ℝ) :
    (∑ j ∈ R.keys, f j) = (∑ j ∈ outward R a, f j) + ∑ j ∈ central R a, f j := by
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not R.keys (fun j => j.1.1 = a.1) f).symm

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem vector_mass [Fintype V] (R : Retained V) (a : V × V) (b₁ : Key V → V → ℝ) :
    (∑ v, R.vector b₁ v) = ((R.sites.card:ℝ) + ∑ j ∈ outward R a, ∑ v, b₁ j v) +
      ∑ j ∈ central R a, ∑ v, b₁ j v := by
  rw [add_assoc,← key_partition]
  simp only [Retained.vector,sum_add_distrib]
  rw [sum_comm,sum_comm (t := R.keys)]
  simp [Lists.point]

include hB hw
omit [DecidableEq I]

theorem average_bound (hc : 0 ≤ C) (hh : ∀ q ∈ S.rows D a, r₁ q ≤ C) :
    (∑ q ∈ S.rows D a, S.tangent D B W a q * r₁ q) ≤ C := by
  have ht : ∑ q ∈ S.rows D a, S.tangent D B W a q ≤ 1 :=
    (S.tangent_total D B W a).le.trans (share_range hB hw S D a).2
  refine (sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (hh q hq) (tangent_nn hB hw S D a q)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hc ht

variable [Fintype V]

include ho hl hf hs hg in
theorem combine_max (hv : S.Volume A) (v : V) (hc : 0 ≤ C)
    (hm : ∀ q, ∑ j ∈ central (Q q) a, b₁ j v ≤ C)
    (hu : ∀ q, ∀ j ∈ outward (Q q) a, b₁ j v ≤ 1)
    (he : ∀ q, ∀ j ∈ outward (Q q) a, ¬ S.withinKey j v → b₁ j v = 0) :
    S.combine D B W a Q b₁ v ≤ 12*((1+A*(l:ℝ)^2)*discount l + C) := by
  have hp := point_charge ho hB hw hl hf hs v
  have ht := outer_total (c₁ := fun j => b₁ j v) ho hB hw hl hf hs hg hv v hu he
  have hh := average_bound (S := S) (D := D) (a := a) (r₁ := fun q => ∑ j ∈ central (Q q) a, b₁ j v)
    hB hw hc (fun q _ => hm q)
  unfold combine Retained.vector
  simp_rw [fun q => key_partition (Q q) a (fun j => b₁ j v),mul_add,sum_add_distrib]
  linarith only [hp,ht,hh]

theorem combine_mass (hc : 0 ≤ C) (hu : 0 ≤ u)
    (hm : ∀ q, (∑ j ∈ central (Q q) a, ∑ v, b₁ j v) ≤ C)
    (he : ∀ q, ((Q q).sites.card:ℝ) + (∑ j ∈ outward (Q q) a, ∑ v, b₁ j v) ≤ u) :
    ∑ v, S.combine D B W a Q b₁ v ≤ 12*(u+C) := by
  unfold combine
  rw [← Finset.mul_sum,sum_comm]
  simp_rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left
    (average_bound hB hw (add_nonneg hu hc) (fun q _ => ?_)) (by norm_num)
  rw [vector_mass _ a]
  exact add_le_add (he q) (hm q)

end Scheme

end LinearCycles.ListChoice
end
