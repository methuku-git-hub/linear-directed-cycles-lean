module

public import LinearCycles.ScoreComponents

/-! Range of the masked sum, second moment of the averaged normalization remainder and second moment of the mass on activated families. -/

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
open Filter
variable [Fintype V]
variable {g₂ : V → ℝ} {x₀ y₀ : V}
variable {q' : Item Ω}

variable {ha : D.Trial s p}
namespace Round
variable (hr : S.Round D B T A N p θ s ha)
include hr

theorem tangent (a : V × V) (q : Item Ω) : 0 ≤ S.tangent D B s.item a q :=
  tangent_nn hr.board hr.weight _ _ _ _

theorem share (a : V × V) : 0 ≤ S.share D B s.item a ∧ S.share D B s.item a ≤ 1 :=
  share_range hr.board hr.weight _ _ _

theorem mask_range (a : V × V) (x : Proposals Ω) :
    0 ≤ S.maskedSum D B s.item (independent ha.law) T N a x ∧
    S.maskedSum D B s.item (independent ha.law) T N a x ≤ 3 := by
  have hh (q) : 0 ≤ S.maskedAt D B s.item (independent ha.law) T N a q x ∧
      S.maskedAt D B s.item (independent ha.law) T N a q x ≤ S.tangent D B s.item a q * 3 := by
    have ht := hr.tangent a q
    have hf := hr.toSmooth.range (S.sub_keep D a q) x
    rw [mask_eq]
    have hb := bit_range (x q.1)
    exact ⟨mul_nonneg ht (sub_nonneg.mpr (mul_le_of_le_one_right hf.1 hb.2)),
      mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg hf.1 hb.1)).trans hf.2) ht⟩
  refine ⟨sum_nonneg fun q _ => (hh q).1,(sum_le_sum fun q _ => (hh q).2).trans ?_⟩
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by norm_num) ((S.tangent_total _ _ _ _).le.trans (hr.share _).2)

theorem active_bound (a : V × V) (x : Proposals Ω) :
    0 ≤ S.activePart D B s.item (independent ha.law) T N a x ∧
    S.activePart D B s.item (independent ha.law) T N a x ≤ 3 * S.activeMass D B s.item a x := by
  rw [activeMass_eq,Finset.mul_sum]
  refine ⟨sum_nonneg fun q _ => mul_nonneg (hr.tangent _ _)
    (mul_nonneg (hr.toSmooth.range (S.sub_keep D a q) x).1 (bit_range _).1),
    sum_le_sum fun q _ => ?_⟩
  rw [mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hr.toSmooth.range (S.sub_keep D a q) x).2 (bit_range _).1) (hr.tangent _ _)

theorem activation_second (hu : ∀ i, S.familyWeight D B s.item a i ≤ trialRate N 2000) :
    (independent ha.law).mean (fun x => S.activeMass D B s.item a x ^ 2) ≤
      p * trialRate N 2000 + p^2 := by
  exact ha.weighted_bits (family_nn hr.board hr.weight S D a)
    ((S.family_total D B s.item a).le.trans (hr.share a).2) hu (by unfold trialRate; positivity)

theorem leftover_second (a : V × V) :
    (independent ha.law).mean (fun x => S.leftoverSum D B s.item (independent ha.law) T N a x ^ 2) ≤
      p * trialRate N 1950 := by
  have hp := ha.pos
  exact weighted_second _ (E := S.rows D a) (w := S.tangent D B s.item a)
    (fun q _ => hr.tangent a q) ((S.tangent_total _ _ _ _).le.trans (hr.share a).2)
    (fun q => S.leftover D B s.item (independent ha.law) T N q (S.keep D a q))
    (by unfold trialRate; positivity) (fun q _ => hr.toSmooth.residual (S.sub_keep D a q))

end Round
end Scheme

end LinearCycles.ListChoice
end
