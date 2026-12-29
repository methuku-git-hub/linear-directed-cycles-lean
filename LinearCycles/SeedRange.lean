module

public import LinearCycles.SeedTable

/-! A possible record at a visited site is one of the locally counted entries. This holds even for a different continuation, provided the turn seeds have already been revealed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Law Region
variable {s}
namespace Network
variable (G : s.Network γ γ₀ τ ξ) {x y : Draw X s.turn.Ω}
    {z : s.turn.Ω} {q : Turn V} {i : s.Index z}
    (hx : (independent G.law).mass x ≠ 0)
    (hz : Sampling.record G.Z G.weight G.T q x = some z)
    (hv : (s.atIndex z i).sites.site v ≠ 0)

include hx hz hv

theorem tails_close (b : Arc V) (hb : b ∈ ends q) :
    ReachWithin (undirected X) (15*s.size^4) v b.1 := by
  have hu := (record_support s.turn.paths G.rates G.frame G.exclude x hx hz).2
  exact reverse_underlying (((G.record_range hx hz hb).trans
    (visit_range hu.ne' i hv)).mono (by omega))

theorem seed_location : coordinates q ⊆ s.nearCoords v := by
  intro j hj
  have h₁ := G.tails_close hx hz hv _ ((ends_pair q q.1).mpr (.inl rfl))
  have h₂ := G.tails_close hx hz hv _ ((ends_pair q q.2).mpr (.inr rfl))
  refine mem_filter.mpr ⟨mem_univ _,v,mem_singleton_self _,?_⟩
  simp only [coordinates,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact h₁.mono (by omega)
  · exact h₂.mono (by omega)
  exact h₁.mono (by omega)

theorem found (he : seeds y q = seeds x q) : z ∈ s.tableAt v y := by
  have hq (b : Arc V) (hb : b ∈ ends q) (hc : choices x b ≠ none) :
      b ∈ s.nearSites v ×ˢ s.nearSites v ∧ Tests.endpoint b (choices x b) ∈ s.nearSites v := by
    have ht := G.tails_close hx hz hv b hb
    have hj := (join_distance s.turn.paths G.frame G.rates hx hc).1
    have hk := short_arc s.turn.paths G.frame G.rates hx hc
    exact ⟨mem_product.mpr ⟨mem_around.mpr (ht.mono (by omega)),
      mem_around.mpr ((ht.trans hk).mono (by omega))⟩,
      mem_around.mpr ((ht.trans hj).mono (by omega))⟩
  obtain ⟨_,hf,hg⟩ := active_pair hz
  obtain ⟨h₁,h₂⟩ := hq q.1 ((ends_pair _ _).mpr (.inl rfl)) hf
  obtain ⟨h₃,h₄⟩ := hq q.2 ((ends_pair _ _).mpr (.inr rfl)) hg
  refine in_table (q := q) (p := (_, _))
    (mem_product.mpr ⟨mem_product.mpr ⟨h₁,h₃⟩,mem_product.mpr ⟨h₂,h₄⟩⟩) ?_
  rw [he]
  unfold Sampling.record pick at hz
  split at hz <;> [skip; contradiction]
  split at hz <;> [skip; contradiction]
  split at hz <;> [skip; contradiction]
  split at hz <;> [contradiction; exact hz]


end Network
end Selection

end LinearCycles.Pieces
end
