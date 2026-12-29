module

public import LinearCycles.LocalPair

/-! Index the terms of a list by its unit masses and keys. Regroup them first by level and then by root site. -/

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
variable {g₂ : V → ℝ} {x₀ y₀ : V}
    {σ : V ⊕ Key V} {ω : ℕ → ℝ}

def sources (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) :=
  (D.foot q).disjSum (S.full D q).keys

def origin : V ⊕ Key V → V := Sum.elim id (fun j => j.1.1)

def depth : V ⊕ Key V → ℕ := Sum.elim (fun _ => 0) Sigma.snd

def coeff (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) :
    V ⊕ Key V → V → ℝ := Sum.elim Lists.point (S.vectors D B W)

omit [DecidableEq I]

theorem Prepared.source [Fintype V] (hrd : S.Prepared D B W Λ A N p θ)
    (hs : σ ∈ S.sources D q) :
    S.LocalVector D (S.coeff D B W σ) (origin σ) (depth σ) := by
  cases σ with
  | inl v => exact LocalVector.unit S D v
  | inr j => exact hrd.single (full_keyed (inr_mem_disjSum.mp hs))

theorem list_sources (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (q : Item Ω) :
    S.listVector D B W q = fun v => ∑ σ ∈ S.sources D q, S.coeff D B W σ v := by
  funext v
  rw [sources,sum_disjSum]
  rfl

omit [Fintype I] [∀ i, Fintype (Ω i)]

theorem origin_mem (hs : σ ∈ S.sources D q) : origin σ ∈ D.foot q := by
  cases σ with
  | inl v => exact inl_mem_disjSum.mp hs
  | inr j => exact (key_full.mp (inr_mem_disjSum.mp hs)).1.2.2.1

theorem Growth.at_roots (hg : S.Growth D A) (hh : h ∈ S.levels) (hw : ∀ v, 0 ≤ g₁ v)
    (q : Item Ω) :
    (∑ a ∈ S.atLevel D q h, g₁ a.1) ≤ A*h * ∑ v ∈ D.foot q, g₁ v := by
  have hm (a) (ha : a ∈ S.atLevel D q h) : a.1 ∈ D.foot q :=
    (mem_tests.mp (mem_filter.mp ha).1).2.2.1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hm,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  let J := (S.atLevel D q h).filter (fun a => a.1 = v)
  have ht : (J.card:ℝ) ≤ A*h := by
    simpa only [card_singleton,Nat.cast_one,one_mul] using
      hg.roots (E := {v}) (J := J) hh (filter_subset _ _)
        (fun a ha => mem_singleton.mpr (mem_filter.mp ha).2)
  refine le_trans (b := ∑ _a ∈ J, g₁ v) (le_of_eq (sum_congr rfl fun a ha =>
    congrArg g₁ (mem_filter.mp ha).2)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht (hw v)

theorem Growth.group_sources (hg : S.Growth D A) (hw : ∀ v, 0 ≤ g₁ v)
    (ho : ∀ h, 0 ≤ ω h) (q : Item Ω) :
    (∑ σ ∈ S.sources D q, ω (depth σ) * g₁ (origin σ)) ≤
      (ω 0 + ∑ h ∈ S.levels, ω h * (A*h)) * ∑ v ∈ D.foot q, g₁ v := by
  rw [sources,sum_disjSum,full_sum,add_mul,Finset.sum_mul,Finset.mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun h hh => ?_)
  change (∑ a ∈ S.atLevel D q h, ω h * g₁ a.1) ≤ _
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.at_roots hh hw q) (ho _)

end Scheme

end LinearCycles.ListChoice
end
