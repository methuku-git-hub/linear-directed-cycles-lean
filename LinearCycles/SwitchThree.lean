module

public import LinearCycles.ExitStars

/-! An arbitrary family of bijections can be turned into a single Euler tour by switches within distance three in each connected graph of exits. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {D : Digraph E} {x y : E} {n : ℕ}
variable (src dst : E → V) (g : ExitGraph src D) (π : Perm E)
  (hπ : ∀ i, src (π i) = dst i) (hc : Crosses src dst)

include g hπ hc

theorem switch_three : ∃ τ : Perm E, (∀ i, ReachWithin D 3 (π i) (τ i)) ∧
    (∀ i, src (τ i) = dst i) ∧ ∀ i j, τ.SameCycle i j := by
  obtain ⟨a,b,ha,hab,hb,hf⟩ := g.stars
  obtain ⟨σ,h₁,h₁'⟩ := class_pass a π
  obtain ⟨τ,h₂,h₂'⟩ := class_pass b σ
  have near (i : E) : ReachWithin D 3 (π i) (τ i) := by
    have he := hab (σ i)
    rw [← h₁ i,h₂ i] at he
    exact ((ha (π i)).trans he).trans (hb (τ i))
  refine ⟨τ,near,fun i => (g.source (near i)).symm.trans (hπ i),
    one_circuit _ _ π τ hπ hc ?_⟩
  intro f he
  obtain ⟨hs,hs'⟩ := h₂' f he
  obtain ⟨hu,hu'⟩ := h₁' f hs
  exact ⟨hu,hf f hu' hs'⟩

theorem euler_three (he : 2 ≤ Fintype.card E) :
    ∃ e : Fin (Fintype.card E) ≃ E,
      ∀ i, src (e (finRotate _ i)) = dst (e i) ∧
        ReachWithin D 3 (π (e i)) (e (finRotate _ i)) := by
  obtain ⟨τ,hu,hτ,ht⟩ := switch_three src dst g π hπ hc
  obtain ⟨e,he⟩ := cyclic_order he τ ht
  refine ⟨e,fun i => ?_⟩
  rw [he]
  exact ⟨hτ _,hu _⟩

end LinearCycles.Tour
end
