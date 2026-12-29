module

public import LinearCycles.InputDomination

/-! Each ordinary influence vector is supported in the ball of radius four times its index. At another root the smaller ball fits inside by the omission rule. -/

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
variable {x' : Proposals Ω}

def withinKey (S : Scheme V) (j : Key V) (z : V) :=
  S.metric.dist j.1.1 z ≤ 4*(j.2:ℝ)

section
omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem stage_site (hv : v ∈ (S.stage D a q h).sites) :
    S.withinKey ⟨a,h⟩ v := by
  have hh : S.metric.dist a.1 v ≤ h := (mem_filter.mp hv).2
  change S.metric.dist a.1 v ≤ 4*(h:ℝ)
  linarith only [hh,Nat.cast_nonneg (α := ℝ) h]

theorem Ordered.fits (ho : S.Ordered) (hj : β ∈ (S.stage D a q h).keys)
    (hz : S.withinKey β z) : S.withinKey ⟨a,h⟩ z := by
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  unfold withinKey at hz
  change S.metric.dist a.1 z ≤ 4*(h:ℝ)
  rw [arrival] at ht
  split at ht
  next he =>
    rw [he] at hz
    linarith only [ht,hz]
  next he =>
    have hw : (5:ℝ) ≤ S.width := by exact_mod_cast ho.wide
    have hh := (le_max_right _ _).trans_lt (other_root hj he)
    linarith only [ht,hz,hh,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) β.2),
      S.metric.triangle a.1 β.1.1 z,Nat.cast_nonneg (α := ℝ) h]

theorem Ordered.interval_zero (ho : S.Ordered) (hv : ¬ S.withinKey ι v)
    (hi : ∀ j, S.keyed j → S.rank j < S.rank ι → ¬ S.withinKey j v → b₁ j v = 0)
    (D : Lists I V Ω) (q : Item Ω) :
    (S.interval D ι q).vector b₁ v = 0 := by
  unfold Retained.vector
  rw [sum_eq_zero (fun z hz => ?_),sum_eq_zero (fun j hj => ?_),zero_add]
  · have hh := interval_earlier ho hj
    exact hi j (full_keyed hh.1) hh.2 (fun he => hv (ho.fits (mem_sdiff.mp hj).1 he))
  · refine ite_eq_right ?_
    rintro rfl
    exact hv (stage_site (mem_sdiff.mp hz).1)

end

omit [DecidableEq I] in
theorem Ordered.vector_support (ho : S.Ordered) (hi : S.keyed ι)
    (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (hv : ¬ S.withinKey ι v) : S.vectors D B W ι v = 0 := by
  induction hn : S.rank ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rw [ho.vector_eq hi,combine]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun q _ => ?_)
    exact mul_eq_zero_of_right _ (ho.interval_zero hv (fun j hj hl he =>
      ih _ (hl.trans_eq hn) hj he rfl) D q)

end Scheme

end LinearCycles.ListChoice
end
