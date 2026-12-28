module

public import LinearCycles.Restricted

/-! Turning two colors of surviving arcs into a cycle of the original
digraph. The lower bound counts just the mandatory arcs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]
open DirectedCycles
variable {V X : Type} (src dst : E → V) (required : E → Prop)

def MandatoryCross : Prop :=
  ∀ U : Finset V, (∃ i, src i ∈ U) → (∃ j, src j ∉ U) →
    ∃ k, src k ∈ U ∧ dst k ∉ U ∧ required k

theorem two_color (D : Digraph X) (point : E → X) (sites : E → E → Set X)
    (hE : 4 ≤ (univ.filter required).card)
    (hc : MandatoryCross src dst required) (hcut : CutCondition src dst required)
    (A : Finset (Cell E)) (t M b k : ℕ)
    (ht : 4 ≤ t)
    (hd : ∀ j, t+1 ≤ (univ.filter fun i => src i = src j ∧ required i).card ∧
      (exits src (src j)).card ≤ M)
    (hr : ∀ i, (row A i).card ≤ b) (hv : ∀ j, (col A j).card ≤ b)
    (hb : 160*b ≤ t) (he : 1600*M*k ≤ t^2)
    (hw : ∀ q ∈ cells src dst, q ∉ A → q.1 ≠ q.2 ∧
      ∃ l, Piece D (sites q.1 q.2) (point q.1) (point q.2) l)
    (hk : ∀ q ∈ cells src dst, q ∉ A → (overlaps src dst sites q).card ≤ k) :
    ∃ C : Cycle D, (univ.filter required).card ≤ C.length := by
  obtain ⟨S,hs,_,π,hπ⟩ := exact_balance src dst required hcut
  have hn : (univ.filter required).card ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe]
    exact card_le_card fun i hi => hs i (mem_filter.mp hi).2
  have hcross : Crosses (corestrict src S) (corestrict dst S) := by
    rintro U ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨k,ha,hb',hk'⟩ := hc U ⟨i.val,hi⟩ ⟨j.val,hj⟩
    exact ⟨⟨k,hs k hk'⟩,ha,hb'⟩
  have h₁ (j : ↥S) := And.intro ((hd j.val).1.trans (exits_ge src S _ required hs))
    ((exits_le src S _).trans (hd j.val).2)
  have h₂ (i : ↥S) := (restricted_row A S i).trans (hr i.val)
  have h₃ (j : ↥S) := (restricted_col A S j).trans (hv j.val)
  suffices ∃ C : Cycle D, Fintype.card ↥S ≤ C.length from
    this.imp fun _ h => hn.trans h
  refine short_tour (corestrict src S) (corestrict dst S) D (corestrict point S)
    (trace sites S) (hE.trans hn) hcross π hπ (restricted A S) t M b k ht h₁ h₂ h₃ hb he ?_ ?_
  · intro p hp ha
    obtain ⟨hv',hu⟩ := restricted_valid src dst A S p hp ha
    obtain ⟨hneq,hh⟩ := hw _ hv' hu
    exact ⟨fun e => hneq (congrArg Subtype.val e),hh⟩
  intro p hp ha
  obtain ⟨hv',hu⟩ := restricted_valid src dst A S p hp ha
  exact (restricted_overlaps src dst sites S p).trans (hk _ hv' hu)

end LinearCycles.Tour
end
