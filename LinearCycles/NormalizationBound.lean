module

public import LinearCycles.CorrectionMoments

/-! An explicit normalization constant from the local growth constant, scheme width and mixed moment estimate. It does not depend on the activation rate. -/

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

def normalizationFactor (S : Scheme V) (A C : ℝ) :=
  3 * (2*A + S.countFactor A * correctionFactor C)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem Growth.positive (hg : S.Growth D A) (hc : 0 ≤ C) :
    0 < S.normalizationFactor A C := by
  have hp := S.countFactor_nn A
  have ht : 0 < correctionFactor C := by unfold correctionFactor; positivity
  unfold normalizationFactor
  linarith only [hg.large,mul_nonneg hp ht.le]

theorem Growth.omitted_hits (hg : S.Growth D A) (ha : S.valid a)
    (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) (ht : 0 ≤ θ) (q : Item Ω) :
    (independent Λ).mean (D.contacts ((S.full D q).sites \ (S.keep D a q).sites)) ≤
      A * S.radius a * θ := by
  rw [removed_sites]
  exact (D.mean_contacts hl _).trans
    (mul_le_mul_of_nonneg_right (hg.bound q a.1 _ (radius_one ha)) ht)

theorem Moments.denominator (hm : S.Moments D q (independent Λ) Z G m C θ)
    (hg : S.Growth D A) (hc : 0 ≤ C) (ha : S.valid a)
    (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) (ht : 0 ≤ θ)
    (hu : S.normalizationFactor A C ≤ M) :
    (S.keep D a q).normalizer D q (independent Λ) (correction (independent Λ) Z G) -
      (S.full D q).normalizer D q (independent Λ) (correction (independent Λ) Z G) ≤
        (2/3)*(M*θ*S.radius a) := by
  have hd := hg.omitted_hits ha hl ht q
  have he := hg.total_charge (q := q) (e := Retained.penalty (independent Λ)
    (correction (independent Λ) Z G) m) ha
    (mul_nonneg (by unfold correctionFactor; positivity : 0 ≤ correctionFactor C) ht) (fun _ hj => hm.penalty hc ht hj)
  refine (hm.dom.cost keep_sites keep_keys (D.contacts_nn _) (fun _ => removed_contact)
    (independent Λ)).trans ?_
  have hp := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ θ * (S.radius a:ℝ))
  have hn := mul_nonneg (hg.positive hc).le (by positivity : 0 ≤ θ * (S.radius a:ℝ))
  unfold normalizationFactor at hp hn
  linarith only [hd,he,hp,hn]

theorem Moments.normalized (hm : S.Moments D q (independent Λ) Z G m C θ)
    (hg : S.Growth D A) (hc : 0 ≤ C) (ha : S.valid a)
    (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) (ht : 0 ≤ θ)
    (hu : S.normalizationFactor A C ≤ M) :
    S.Normalized D (independent Λ) (correction (independent Λ) Z G) q a (M*θ) :=
  ⟨hm.dom.floor hm.small,(hm.dom.subset keep_sites keep_keys).floor hm.small,
    hm.denominator hg hc ha hl ht hu⟩

end Scheme

end LinearCycles.ListChoice
end
