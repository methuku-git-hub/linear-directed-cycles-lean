module

public import LinearCycles.AcceptedHits

/-! Remove the departing families and the rows receiving accepted weak hits. Strong hits have already been assigned zero weight by the preliminary multiplier. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset (I × I)} {C : Finset I} {f : ∀ i, Ω i} {s' : State I V Ω}
  {B' : Board V} {M c₀ : ℝ} {Z : V × V → ℕ → ℝ}

def surviving (F : RoundData I V Ω) (x : Proposals Ω) (C : Finset I) (q : Item Ω) :=
  if q.1 ∈ C ∨ F.touched x C q then 0 else F.preliminary x q

namespace Ready
variable (hr : F.Ready)
include hr

theorem surviving_range (x : Proposals Ω) (C : Finset I) (q : Item Ω) :
    0 ≤ F.surviving x C q ∧ F.surviving x C q ≤ F.preliminary x q := by
  have hn : 0 ≤ F.preliminary x q := mul_nonneg (hr.round.weight q) (hr.row_bounds true q x).1
  rw [surviving]
  split <;> [exact ⟨le_rfl,hn⟩;exact ⟨hn,le_rfl⟩]

omit hr [Fintype V] in
theorem surviving_pos (hp : 0 < F.surviving x C q) :
    ¬ F.touched x C q ∧ 0 < F.preliminary x q := by
  rw [surviving] at hp
  split at hp
  · exact (lt_irrefl _ hp).elim
  next h => exact ⟨fun hh => h (.inr hh),hp⟩

def after (hr : F.Ready) (x : Proposals Ω) (C : Finset I) (f : ∀ i, Ω i) : State I V Ω where
  waiting := F.s.waiting \ C
  past := F.s.past ∪ F.D.acceptedEnds C f
  weight i a := F.surviving x C ⟨i,a⟩
  nonneg _ _ := (hr.surviving_range _ _ _).1
  gone i hi a := by
    by_cases he : i ∈ C
    · simp [surviving,he]
    have hh : i ∉ F.s.waiting := fun hw => hi (mem_sdiff.mpr ⟨hw,he⟩)
    simp [surviving,RoundData.preliminary,State.item,F.s.gone i hh]

theorem removed (hx : Drawn F.trial F.T F.N F.τ x H f) :
    F.D.Removed F.s (hr.after x (served x H) f) (served x H) f := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro i b hp
    exact pos_of_mul_pos_left (surviving_pos (q := ⟨i,b⟩) hp).2 (hr.row_bounds true _ _).1
  intro i _ b hp j hj v hv
  let q : Item Ω := ⟨i,b⟩
  obtain ⟨ht,hh⟩ := surviving_pos (q := q) hp
  obtain ⟨hv,hz,he⟩ := hv
  have hm : v ∈ F.D.offered j (x j) := by
    rw [hx.names j (hx.kept.active hj)]
    exact hz
  by_cases hs : F.D.strong i v
  · have hu : (F.S.full F.D q).hard F.D q x := ⟨v,hv,⟨hv,j,hm,he⟩,hs⟩
    have heq : F.preliminary x q = 0 := Scheme.hard_zero hu
    exact (not_lt_of_ge heq.le) hh
  exact ht ⟨j,hj,v,hv,hm,he.resolve_left (mt (F.D.covers i v) hs),hs⟩

theorem after_le (x : Proposals Ω) (C : Finset I) (f : ∀ i, Ω i) (q : Item Ω) :
    (hr.after x C f).item q ≤ F.preliminary x q := (hr.surviving_range x C q).2

end Ready
end RoundData

end LinearCycles.ListChoice
end
