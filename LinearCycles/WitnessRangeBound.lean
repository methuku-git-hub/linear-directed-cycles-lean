module

public import LinearCycles.WitnessReads

/-! When the range of a constraint is at most sixty base radii, all coins used by a witness are within a hundred base radii of its arc tails. -/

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
open Region
variable [Fintype E] {V : Type} {X : Digraph V} {src dst : E → V}
  {u : ℕ} {i j : ↥L} {v : V} {y : ↥L → Bool}

def station (dst : E → V) (i : ↥L) := dst i.val.1

def RangeBound (X : Digraph V) (u : ℕ) (dst : E → V)
    (C : Rules ↥L (fun _ : ↥L => Bool)) :=
  ∀ t, ∀ i ∈ C.uses t, ∀ j ∈ C.uses t,
    ReachWithin (undirected X) (60*u) (station dst i) (station dst j)

theorem station_incident (hl : L ⊆ cells src dst)
    (hs : ∀ x, ReachWithin (undirected X) (6*u) (src x) (dst x)) (hi : i ∈ incident L W) :
    Region.Near X (6*u) (W.image src) (station dst i) := by
  rcases (incident_mem i).mp hi with h|h
  · exact ⟨_,mem_image_of_mem _ h,hs _⟩
  have he : src i.val.2 = dst i.val.1 := (mem_filter.mp (hl i.property)).2
  exact Region.Near.of_mem (mem_image.mpr ⟨_,h,he⟩)

theorem witness_local (hl : L ⊆ cells src dst)
    (hs : ∀ x, ReachWithin (undirected X) (6*u) (src x) (dst x))
    (hc : C.reads id) (hd : RangeBound X u dst C)
    (ha : Agree (region X (2*u) (station dst) (W.image src)) y z) :
    witnessFail C m₀ K k W y ↔ witnessFail C m₀ K k W z := by
  refine witness_congr C hc (fun i hi => ha i ?_) (fun j hj => ha j ?_)
  · exact mem_filter.mpr ⟨mem_univ _,(station_incident hl hs hi).mono (by omega)⟩
  obtain ⟨t,ht,hj⟩ := mem_biUnion.mp hj
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp ht).2
  have hh : i ∈ incident L W := by
    by_contra h
    exact he (ite_eq_right h)
  exact mem_filter.mpr ⟨mem_univ _,(station_incident hl hs hh).chain
    (hd t i hi j hj) (by omega)⟩

end LinearCycles.Cascade
end
