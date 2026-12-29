module

public import LinearCycles.ReturnBand

/-! The two consecutive costs control the initial and terminal levels of the middle turn. This yields the three protection conditions for trimming. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V : Type} {m : ℕ} {i j : Fin m} {a b k r d : ℕ} {v : V} {δ x y : ℝ}
namespace Returns

namespace Labels
variable {L : Labels V m} {P M Q F : V → Counts} {A : Levels V}
variable {F' : V → Counts} {A' : Levels V}
    (h : L.Certified δ i r d F A) (g : L.Certified δ j r d F' A')

include h g

theorem Certified.near (hi : v ∈ A.vertices) (hj : v ∈ A'.vertices) :
    i = j ∨ finRotate m i = j ∨ finRotate m j = i := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  exact (h.visit _ _ ha).near (g.visit _ _ hb)

variable (hδ : 0 ≤ δ) (hne : i ≠ j) (hc : ∀ v, ((F v).add (F' v)).cost < δ^2)
include hδ hne hc

theorem Certified.initial (hv : v ∈ A.vertices) (ha : A' v a) : a = 0 := by
  obtain ⟨b,hb⟩ := hv
  by_contra he
  obtain ⟨l,hl⟩ := (h.visit _ _ hb).common (g.visit _ _ ha) (fun _ _ _ => hne)
  exact (hc v).not_ge (Counts.charged hδ ((h.visit _ _ hb).paid l hl)
    (g.front _ _ ha (Nat.pos_of_ne_zero he) l hl) (Counts.from_right _ _))

theorem Certified.terminal (hv : v ∈ A'.vertices) (ha : A v a) : a = r := by
  obtain ⟨b,hb⟩ := hv
  by_contra he
  obtain ⟨l,hl⟩ := (h.visit _ _ ha).common (g.visit _ _ hb) (fun _ _ _ => hne)
  exact (hc v).not_ge (Counts.charged hδ (h.back _ _ ha ((h.bounded _ _ ha).lt_of_ne he) l hl)
    ((g.visit _ _ hb).paid l hl) (Counts.from_left _ _))

omit g hne hc in
theorem Certified.protected_levels {l : Fin m} {B C : Levels V}
    (h₁ : L.Certified δ j r d P B) (h₂ : L.Certified δ l r d Q C)
    (hj : j ≠ i) (hl : i ≠ l)
    (hi : ∀ v, ((P v).add (F v)).cost < δ^2)
    (ho : ∀ v, ((F v).add (Q v)).cost < δ^2) :
    A.Protected B.vertices C.vertices r d := by
  refine ⟨fun _ hv _ ha => h₁.initial h hδ hj hi hv ha,
    fun _ hv _ ha => h.terminal h₂ hδ hl ho hv ha,?_⟩
  intro v a b ha hb
  by_contra! hlt
  exact (ho v).not_ge ((h.closed _ _ _ ha hb hlt).trans (Counts.left_cost _ _))

end Labels

end Returns
end LinearCycles.Sampling
end
