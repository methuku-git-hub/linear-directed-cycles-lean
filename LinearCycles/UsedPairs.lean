module

public import LinearCycles.HallSides

/-! The union of k permutations has at most k used offers in each row or column. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable {V : Type} {src dst : E → V} {A B T : Finset E} {O F : Finset (Cell E)}
  {K : ℝ} {b : Bool} {v : V}

def played (T : Finset E) (σ : Equiv.Perm ↥T) :=
  univ.image fun x : T => (x.val,(σ x).val)

theorem mem_played {σ : Equiv.Perm ↥T} {q : Cell E} :
    q ∈ played T σ ↔ ∃ x : T, (x.val,(σ x).val) = q := by simp [played]

theorem played_once (σ : Equiv.Perm ↥T) (b : Bool) (x : E) :
    (lineAt (played T σ) b x).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro q hq p hp
  obtain ⟨hq,hx⟩ := mem_line.mp hq
  obtain ⟨hp,hy⟩ := mem_line.mp hp
  obtain ⟨z,rfl⟩ := mem_played.mp hq
  obtain ⟨y,rfl⟩ := mem_played.mp hp
  have he : z = y := by
    cases b
    · exact Subtype.ext (hx.trans hy.symm)
    exact σ.injective (Subtype.ext (hx.trans hy.symm))
  rw [he]

def used (T : Finset E) (σ : Fin k → Equiv.Perm ↥T) :=
  univ.biUnion fun i => played T (σ i)

theorem used_bound (σ : Fin k → Equiv.Perm ↥T) (b : Bool) (x : E) :
    ((lineAt (used T σ) b x).card:ℝ) ≤ k := by
  have hs : lineAt (used T σ) b x ⊆ univ.biUnion (fun i => lineAt (played T (σ i)) b x) := by
    intro q hq
    obtain ⟨hu,he⟩ := mem_line.mp hq
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,hi,mem_line.mpr ⟨hp,he⟩⟩
  apply Nat.cast_le.mpr
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := univ) (fun i _ => played_once (σ i) b x)

end LinearCycles.Cascade
end
