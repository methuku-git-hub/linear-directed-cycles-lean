module

public import LinearCycles.MultiplierProducts

/-! A root near an end set must lie in one of two enlarged balls. A single bound on the number of such roots is used for both activation and weak-charge estimates. -/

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


def nearEnd (S : Scheme V) (D : Lists I V Ω) (i : I) (v : V) :=
  ∃ z ∈ D.ends i, S.metric.dist v z ≤ S.horizon + 4*S.height

def FewEnds (S : Scheme V) (D : Lists I V Ω) (N : ℕ) :=
  ∀ q i, (((D.foot q).filter (S.nearEnd D i)).card:ℝ) ≤ endCount N

def CoveredEnds (S : Scheme V) (D : Lists I V Ω) (r : ℝ) :=
  ∀ i, ∃ y z, ∀ v ∈ D.ends i, S.metric.dist y v ≤ r ∨ S.metric.dist z v ≤ r

omit [Fintype I] [∀ i, Fintype (Ω i)] [DecidableEq I] [Fintype V]

theorem horizon_nn (S : Scheme V) : 0 ≤ S.horizon := by unfold horizon; positivity

theorem near_self (S : Scheme V) (hv : v ∈ D.ends i) : S.nearEnd D i v :=
  ⟨_,hv,by rw [S.metric.self]; have := S.horizon_nn; positivity⟩

theorem CoveredEnds.few {r : ℝ} (he : S.CoveredEnds D r) (hg : S.Growth D A)
    (hr : 1 ≤ r) (hn : 2*A*(r + S.horizon + 4*S.height) ≤ endCount N) :
    S.FewEnds D N := by
  intro q i
  obtain ⟨y,z,hz⟩ := he i
  let u := r + S.horizon + 4*S.height
  have hu : 1 ≤ u := by
    unfold u
    linarith only [hr,S.horizon_nn,Nat.cast_nonneg (α := ℝ) S.height]
  have hs : (D.foot q).filter (S.nearEnd D i) ⊆ S.inside D q y u ∪ S.inside D q z u := by
    intro v hv
    obtain ⟨hv,w,hw,hw'⟩ := mem_filter.mp hv
    rw [S.metric.symm] at hw'
    have hmem (a) (ha : S.metric.dist a w ≤ r) : v ∈ S.inside D q a u := by
      refine mem_filter.mpr ⟨hv,?_⟩
      unfold u
      linarith only [ha,hw',S.metric.triangle a w v]
    exact mem_union.mpr ((hz w hw).imp (hmem y) (hmem z))
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  refine hh.trans ((add_le_add (hg.bound _ _ _ hu) (hg.bound _ _ _ hu)).trans ?_)
  unfold u
  linarith only [hn]

theorem FewEnds.short (hf : S.FewEnds D N) (hl : ∀ q, ((D.foot q).card:ℝ) ≤ (N:ℝ)^2) :
    D.Short N := by
  refine ⟨fun i a => hl ⟨i,a⟩,fun i j q => ?_⟩
  refine le_trans ?_ (hf ⟨j,q⟩ i)
  refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,S.near_self hv'⟩

end Scheme

end LinearCycles.ListChoice
end
