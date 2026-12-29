module

public import LinearCycles.WitnessTail
public import LinearCycles.LocalFamily

/-! A witness reads only the incident coins and coins on constraints meeting them. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable (C : Rules ↥L (fun _ : ↥L => Bool)) {s : C.Id → ℝ}
variable {y : ↥L → Bool} {J : Finset ↥L}

theorem seen (h : Agree J y z) (hj : ∀ hq : q ∈ L, (⟨q,hq⟩ : ↥L) ∈ J) :
    q ∈ offers L y ↔ q ∈ offers L z := by
  rw [offer_mem,offer_mem]
  exact exists_congr fun hq => by rw [h _ (hj hq)]

theorem short_congr (ha : Agree (incident L W) y z) (b : Bool) (x : E) (hx : x ∈ W) :
    short (offers L y) m₀ K b x ↔ short (offers L z) m₀ K b x := by
  have hh : lineAt (offers L y) b x = lineAt (offers L z) b x := by
    ext q
    rw [mem_line,mem_line]
    refine and_congr_left fun he => seen ha (fun hq => (incident_mem _).mpr ?_)
    have hu : endAt b q ∈ W := he.symm ▸ hx
    cases b
    · exact .inl hu
    exact .inr hu
  unfold short toMust
  rw [hh]

theorem shortage_congr (ha : Agree (incident L W) y z) (b : Bool) :
    shortages L m₀ K W b y ↔ shortages L m₀ K W b z := by
  unfold shortages
  rw [filter_congr (fun x hx => short_congr (m₀ := m₀) (K := K) ha b x hx)]

theorem inside_congr (ha : Agree (incident L W) y z) :
    innerOffers (offers L y) W = innerOffers (offers L z) W := by
  ext q
  rw [mem_innerOffers,mem_innerOffers]
  exact and_congr_left fun he => seen ha (fun _ => (incident_mem _).mpr (.inl he.1))

theorem witness_congr (h : C.reads id) (ha : Agree (incident L W) y z)
    (hb : Agree (neighborhood C.uses C.uses (mark (incident L W))) y z) :
    witnessFail C m₀ K k W y ↔ witnessFail C m₀ K k W z := by
  unfold witnessFail danger
  rw [inside_congr ha,shortage_congr ha,shortage_congr ha,
    risk_local C.uses C.uses C.fee (mark (incident L W)) h _ _ y z hb]

end LinearCycles.Cascade
end
