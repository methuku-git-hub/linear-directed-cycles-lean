module

public import LinearCycles.Enforcement

/-! Carry the finite erasure procedure back to the waiting-list state. Earlier choices, departures and all previously erased lists are preserved. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}
variable {T : I → V → ℝ} {N K B₁ d D₂ : ℕ} {p y c₀ M₁ : ℝ} {τ : I → ℝ}
  {Z : V × V → ℕ → ℝ} {H : Finset (I × I)} {f : ∀ i, Ω i}
  {s' : State I V Ω} {J : Finset I}

def reweight (s : State I V Ω) (W : Item Ω → ℝ) (hw : ∀ q, 0 ≤ W q) (he : ∀ q, W q ≤ s.item q) :
    State I V Ω where
  waiting := s.waiting
  past := s.past
  weight i a := W ⟨i,a⟩
  nonneg _ _ := hw _
  gone i hi a := le_antisymm ((he ⟨i,a⟩).trans_eq (s.gone i hi a)) (hw _)

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem reweight_removed (hr : D.Removed s s' J f) (hw : ∀ q, 0 ≤ W q)
    (he : ∀ q, W q ≤ s'.item q) : D.Removed s (reweight s' W hw he) J f := by
  exact ⟨hr.waiting,hr.ends,fun i a hp => hr.support i a (hp.trans_le (he ⟨i,a⟩)),
    fun i hi a hp => hr.erased i hi a (hp.trans_le (he ⟨i,a⟩))⟩

def Within (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (Γ Y : I → ℝ) (ρ₀ : ℝ) (s : State I V Ω) :=
  ∀ i ∈ s.waiting, L.total S D B Γ Y ρ₀ s.item i ≤ 15/1000

theorem Fixed.finish (hf : Fixed B Γ Y ρ₀) (hu : L.Adequate S D) (hr : D.Removed s s' J f) :
    ∃ t, D.Removed s t J f ∧ (∀ q, t.item q ≤ s'.item q) ∧
      L.Enforced S D B Γ Y t.item ∧
      ∀ i, L.total S D B Γ Y ρ₀ t.item i ≤ L.total S D B Γ Y ρ₀ s'.item i := by
  obtain ⟨w,hw,he,hh,hl⟩ := hf.enforce (W := s'.item) (fun _ => s'.nonneg _ _) hu
  exact ⟨reweight s' w hw he,reweight_removed hr hw he,he,hh,hl⟩

theorem Within.range (hn : L.Within S D B Γ Y ρ₀ s) (hf : Fixed B Γ Y ρ₀) (hi : i ∈ s.waiting) :
    8/10 ≤ rawAmount s i ∧ rawAmount s i ≤ 12/10 := by
  have he := valid (W := s.item) hf.premium (prices_nn hf.signal L S D B s.item) (fun _ => s.nonneg _ _) L S D ρ₀ i
  have hu := Capacity.mass_range he.net (hn i hi)
  rwa [mass] at hu

theorem Sites.site (hs : L.Sites D s.item) (i : I) (v : V) : D.site s i v ≤ L.cap i v :=
  (site_sum _ _ _ _).ge.trans (hs i v)

theorem Enforced.strong (he : L.Enforced S D B Γ Y s.item)
    (hl : ∀ i v, D.strong i v → L.cap i v ≤ h) : StrongCap D s h :=
  fun i v hv => (he.sites.site i v).trans (hl i v hv)

theorem Enforced.premium [Fintype V] (hl : L.size = N) (hk : L.power = K)
    (he : L.Enforced S D B (D.premium T (p^4) y (priceScale N K) τ) Y s.item) :
    PremiumCap D s T p y τ N K := by
  intro v
  have hu := he.roots v
  rw [hl,hk] at hu
  exact hu

end Limits

end LinearCycles.ListChoice
end
