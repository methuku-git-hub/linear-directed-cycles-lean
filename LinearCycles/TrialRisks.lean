module

public import LinearCycles.TrialMargins

/-! Rejection incidence and the local tail for all subthreshold charges, at the stated powers of the scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}
variable {η : ℝ} {F : ∀ i, Option (Ω i) → Prop}
    {x : ∀ i, Option (Ω i)} {C : Finset I}
variable {S : Finset I} (h : D.Trial s p) (ht : D.Pins T N) (hN : ChargeScale N)

def reaches (D : Lists I V Ω) (i l : I) :=
  ∃ a, ∃ v ∈ D.sites l a, v ∈ D.ends i

include ht in
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem bill_reaches {H : I → V → Prop} (hb : D.bill T i H l a ≠ 0) : D.reaches i l := by
  cases a
  · simp [bill,offered] at hb
  next q =>
    by_contra hn
    apply hb
    refine sum_eq_zero fun v hv => ?_
    have he : v ∉ D.ends i := fun h' => hn ⟨q,v,hv,h'⟩
    simp [ht.outside i v he]

namespace Trial
open Rejection
include ht hN

theorem incidence_bound (hs : D.Short N) (hc : D.Capped s T) (hp : h.Sparse)
    (δ : ℝ) (F : ∀ i, Option (Ω i) → Prop) (i : I) :
    incidence h.law (D.clashes T δ (heavyCut N) F) i ≤
      (h.law i).prob (F i) + p^2 * (N:ℝ)^43 := by
  have hp' := h.pos
  have hm := h.load_bound ht hc hp δ hN.cut (hN.mu_lower hp') (hN.mu_upper hp')
  refine (incident h.law F _ i (by positivity) hm
    (h.mean_cap i (fun a => ((D.labels T δ (heavyCut N) i a).card:ℝ))
      (by simp [labels_none D T δ hN.cut]) (by positivity : 0 ≤ 2*(N:ℝ)^22)
      (fun a => (ht.labels_card hs δ hN.cut i a).trans hN.cards))).trans_eq ?_
  ring

theorem light_bound (hc : D.Capped s T) (hp : h.Sparse) (hu : p ≤ heavyCut N)
    (δ : ℝ) (i : I) (hl : ∀ l, D.reaches i l → l ∈ S) :
    Reliable h.law S (exponent N) (within (D.light T δ (heavyCut N) i) (allowance N/2)) := by
  have hr (l a) := ht.light_range hN.cut δ i l a
  have := hN.pos
  refine (within_reliable h.law (D.light T δ (heavyCut N) i) (S := S) ?_
    (fun l a => (hr l a).1) (fun l a => (hr l a).2.1) hN.cut
    (by unfold allowance; positivity : 0 < allowance N/2) ?_).weaken (Subset.refl _)
    ((le_div_iff₀ (mul_pos (by norm_num) hN.cut)).mpr hN.tail)
  · intro l a _ h'
    apply hl
    refine bill_reaches ht (H := fun j v => D.high T δ i j v ∨ D.weakHit i j v) (a := a) ?_
    intro hz
    change D.charge T δ i l a = 0 at hz
    simp [light,hz] at h'
  exact (sum_le_sum fun l _ => Law.mono _ fun a => (hr l a).2.2).trans
    ((h.full_mean ht hc hp δ i).trans (hN.light_mean h.pos hu))

end Trial
end Lists

end LinearCycles.ListChoice
end
