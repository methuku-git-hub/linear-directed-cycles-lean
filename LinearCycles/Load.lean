module

public import LinearCycles.TurnTotals

/-! Counting failure tests and ordered intersection tests on the
surviving arcs by injecting them into an incident load. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} {R : Bool → Finset (Arc V)}

abbrev Turn (V : Type) := Cell (Arc V)
abbrev TestId (V : Type) := Turn V ⊕ (Turn V × Turn V)

def pair (q : Cell (Active R)) : Turn V := forget (unionArcs R) q
def singleId (q : Cell (Active R)) : TestId V := .inl (pair q)
def doubleId (q : Cell (Active R) × Cell (Active R)) : TestId V := .inr (pair q.1,pair q.2)

theorem single_inj : Function.Injective (singleId (R := R)) := fun _ _ h =>
  forget_inj _ (Sum.inl.inj h)

theorem double_inj : Function.Injective (doubleId (R := R)) := by
  intro y z h
  have he : (pair y.1,pair y.2) = (pair z.1,pair z.2) := Sum.inr.inj h
  exact Prod.ext (forget_inj _ (congrArg Prod.fst he)) (forget_inj _ (congrArg Prod.snd he))

theorem price_count {α : Type} (Y : Finset α) (f : α → TestId V)
    (hf : Function.Injective f) {H : Finset (TestId V)} {w : TestId V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hh : ∑ i ∈ H, w i < 1)
    {c : ℝ} (h : ∀ i ∈ Y, f i ∈ H ∧ c ≤ w (f i)) :
    (Y.card : ℝ)*c < 1 := by
  rw [← nsmul_eq_mul,← sum_const]
  have hs : Y.image f ⊆ H := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (h i hi).1
  refine lt_of_le_of_lt ?_ hh
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hw j))
  rw [sum_image hf.injOn]
  exact sum_le_sum fun i hi => (h i hi).2

def incidents (E : Finset (Cell (Active R))) (s : Active R → Active R → Set V) :=
  E.biUnion fun q => (overlaps start finish s q).image (q,·)

theorem mem_incidents {E : Finset (Cell (Active R))} {s : Active R → Active R → Set V}
    {q : Cell (Active R) × Cell (Active R)} :
    q ∈ incidents E s ↔ q.1 ∈ E ∧ q.2 ∈ overlaps start finish s q.1 := by
  constructor
  · intro h
    obtain ⟨u,hu,hq⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact ⟨hu,hv⟩
  · rintro ⟨h₁,h₂⟩
    exact mem_biUnion.mpr ⟨q.1,h₁,mem_image.mpr ⟨q.2,h₂,rfl⟩⟩

theorem incidents_count (E : Finset (Cell (Active R))) (s : Active R → Active R → Set V) :
    ((incidents E s).card : ℝ) = ∑ q ∈ E, ((overlaps start finish s q).card : ℝ) := by
  unfold incidents
  rw [card_biUnion,Nat.cast_sum]
  · exact sum_congr rfl fun q _ => congrArg (Nat.cast (R := ℝ))
      (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
  intro u _ v _ h
  refine disjoint_left.mpr fun p hu hv => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  obtain ⟨y,_,he⟩ := mem_image.mp hv
  exact h (congrArg Prod.fst he).symm

end LinearCycles.Tests
end
