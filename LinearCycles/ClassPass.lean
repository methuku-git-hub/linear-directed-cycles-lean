module

public import LinearCycles.TourOrder
public import DirectedCycles.BoundedWalks

/-! Perform all interchanges within each class of a partition. The resulting invariant functions are constant on the classes, while each image stays in its original class. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable (c : E → E)

theorem class_edges (M : Finset (E × E)) (h : ∀ p ∈ M, c p.1 = c p.2) (π : Perm E) :
    ∃ σ : Perm E, (∀ i, c (π i) = c (σ i)) ∧
      ∀ f, Stable σ f → Stable π f ∧ ∀ p ∈ M, f p.1 = f p.2 := by
  induction M using Finset.induction_on with
  | empty => exact ⟨π,fun _ => rfl,fun _ hf => ⟨hf,by simp⟩⟩
  | @insert p M _ ih =>
    obtain ⟨σ,hs,hf⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    obtain ⟨τ,ht,hu⟩ := interchange σ p.1 p.2
    refine ⟨τ,?_,?_⟩
    · intro i
      have hp := h p (mem_insert_self _ _)
      rw [hs]
      rcases ht i with e|⟨e,e'⟩|⟨e,e'⟩
      · rw [e]
      · rw [e,e',hp]
      rw [e,e',hp]
    intro f ht'
    obtain ⟨h,h'⟩ := hu f ht'
    obtain ⟨h₁,h₂⟩ := hf f h
    exact ⟨h₁,by simpa using And.intro h' h₂⟩

def onClasses (c : E → E) (f : E → ℤ) := ∀ i j, c i = c j → f i = f j

theorem class_pass (π : Perm E) :
    ∃ σ : Perm E, (∀ i, c (π i) = c (σ i)) ∧
      ∀ f, Stable σ f → Stable π f ∧ onClasses c f := by
  let M := univ.filter fun p : E × E => c p.1 = c p.2
  obtain ⟨σ,he,hf⟩ := class_edges c M (fun _ h => (mem_filter.mp h).2) π
  exact ⟨σ,he,fun f h => ⟨(hf f h).1,fun i j hij =>
    (hf f h).2 (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩)⟩⟩

variable (src dst : E → V)

theorem one_circuit (π τ : Perm E) (hπ : ∀ i, src (π i) = dst i) (hc : Crosses src dst)
    (he : ∀ f, Stable τ f → Stable π f ∧ ∀ i j, src i = src j → f i = f j) :
    ∀ i j, τ.SameCycle i j := by
  intro i j
  let f := fun k => if τ.SameCycle i k then (1:ℤ) else 0
  have hτ : Stable τ f := by intro k; simp only [f,Perm.sameCycle_apply_right]
  obtain ⟨hp,hh⟩ := he f hτ
  let U := (univ.filter fun k => f k = 1).image src
  have hu (k : E) : src k ∈ U ↔ f k = 1 := by
    constructor
    · intro h
      obtain ⟨a,ha,e⟩ := mem_image.mp h
      exact (hh k a e.symm).trans (mem_filter.mp ha).2
    exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := hc U ⟨i,(hu i).mpr (ite_eq_left (Perm.SameCycle.refl _ _))⟩
    ⟨j,by rw [hu]; simp [f,hn]⟩
  exact hk' (by rw [← hπ,hu,hp]; exact (hu k).mp hk)

end LinearCycles.Tour
end
