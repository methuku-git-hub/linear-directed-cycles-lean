module

public import LinearCycles.OfferRoles

/-! An arc with too few offers, too many saturated offers or too many lost neighbors may be removed. Each reason survives restriction to a union of components. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}
variable (w : Wiring src m₀)

def toMust (O : Finset (Cell E)) (m₀ : E → Prop) (b : Bool) (x : E) :=
  (lineAt O b x).filter fun q => m₀ (endAt (!b) q)

def short (O : Finset (Cell E)) (m₀ : E → Prop) (K : ℝ) (b : Bool) (x : E) :=
  ((toMust O m₀ b x).card:ℝ) < K/2

def spent (F : Finset (Cell E)) (K : ℝ) (b : Bool) (x : E) :=
  K/100 ≤ ((lineAt F b x).card:ℝ)

def reason (O F : Finset (Cell E)) (K : ℝ) (S : Finset E) (x : E) :=
  (∃ b, short O m₀ K b x) ∨ (∃ b, spent F K b x) ∨ w.poor S x

theorem keep_poor (hc : Closed (adjacent src dst) W U) (hx : x ∈ U)
    (hp : w.poor W x) : w.poor U x := by
  have he {y} (hy : y ∈ W) (hs : src y = src x) : y ∈ U :=
    hc hx hy (mem_adj.mpr ⟨true,true,hs.symm⟩)
  rcases hp with ⟨hm,h⟩|⟨hm,h⟩
  · left
    refine ⟨hm,h.trans (card_le_card ?_)⟩
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,he (mem_filter.mp hj).2 (w.target_info j hm).1⟩
  exact .inr ⟨hm,he h (w.parent_info _).1⟩

theorem reason_local (hs : O ⊆ cells src dst) (F : Finset (Cell E)) (K : ℝ) :
    Local (adjacent src dst) O (reason w O F K) := by
  constructor
  · intro q hq
    have he := (mem_filter.mp (hs hq)).2
    exact ⟨mem_adj.mpr ⟨true,false,he⟩,mem_adj.mpr ⟨false,true,he.symm⟩⟩
  · intro S W h x hx
    exact hx.imp_right (fun hh => hh.imp_right (w.poor_mono h))
  intro W U hc x hx hp
  exact hp.imp_right (fun hh => hh.imp_right (keep_poor w hc hx))

theorem clean_stable (h : Clean (adjacent src dst) O (reason w O F K) K cap S)
    {T : Finset E} (ht : T ⊆ univ \ S) (hm : ∀ x ∉ S, m₀ x → x ∈ T) :
    w.Stable T := by
  refine w.down ?_ ht (fun x hx => hm x (mem_sdiff.mp hx).2)
  intro x hx hp
  have he : univ \ (univ \ S) = S := by ext; simp
  rw [he] at hp
  exact h.1 x (mem_sdiff.mp hx).2 (.inr (.inr hp))

end LinearCycles.Cascade
end
