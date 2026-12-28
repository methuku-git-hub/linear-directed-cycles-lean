module

public import LinearCycles.PathBridge
public import LinearCycles.ArcCosts
public import LinearCycles.DiffuseCenters

/-! Choose centers avoiding all pairs where the retained passage fails too often. For every remaining triple its seed has positive mass on an actual retained outcome. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable (P : Paths X (two (Q K)) A)

theorem passage_centers (s : Diffuse X e r K D L₀ ξ) (ht : VertexTransitive X)
    (ht' : 0 < τ) (hs : τ ≤ 1/10^6) (hξ : 3*ξ ≤ τ^4) (hm : 1 ≤ m)
    (hb : 200*L₀*(m*(2*D⁻¹*(τ^4)⁻¹)) ≤ τ^4)
    (hl : 2*P.loss ≤ (Fintype.card V:ℝ)*ξ) :
    ∃ T E Z, Frame X r K D τ m T E Z ∧ (∀ u j v, P.rejected u j v → T u j v = 0) := by
  obtain ⟨T,E,Z,hp,he,hc⟩ := s.centers ht ht' (by linarith) hξ hm hb P.symmetry (P.mask_bound ht hl)
  exact ⟨T,E,Z,⟨ht,s.st,s.span,by linarith,ht',hs,hp,hc⟩,he⟩

variable (h : Frame X r K D τ m T E Z) (he : ∀ u j v, P.rejected u j v → T u j v = 0)
include h he

theorem possible {j : V} (hu : T u j v ≠ 0) :
    two (Q K) u v ≠ 0 ∧ ¬ P.rejected u u v := by
  refine ⟨?_,fun hr => hu (he _ _ _ hr)⟩
  have ht := lt_of_le_of_ne (h.pr.nonneg u j v) (Ne.symm hu)
  rw [(h.pr.discrete _ _ _).resolve_left hu] at ht
  exact ne_of_gt (ht.trans_le (single_le_sum (f := fun z => Q K u z * Q K z v)
    (fun _ _ => mul_nonneg ((Q_stochastic h.st).nonneg _ _)
      ((Q_stochastic h.st).nonneg _ _)) (mem_univ j)))

theorem reaches {j : V} (hu : T u j v ≠ 0) {z : Option A}
    (hz : (P.bridge u v).mass z ≠ 0) : ∃ a, z = some a ∧ 0 < P.value u v a := by
  obtain ⟨hn,hr⟩ := possible P h he hu
  exact P.realized hn hr hz

end LinearCycles.Sampling
end
