module

public import LinearCycles.UsedPairs

/-! Extract disjoint perfect matchings by repeatedly excluding all previously used pairs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable {V : Type} {src dst : E → V} {A B T : Finset E} {O F : Finset (Cell E)}
  {K : ℝ} {b : Bool} {v : V}

structure Pack (T : Finset E) (O : Finset (Cell E)) (k : ℕ) where
  perm : Fin k → Equiv.Perm ↥T
  allowed : ∀ i, Uses O T (perm i)
  distinct : ∀ x, Function.Injective fun i => perm i x

def Pack.add (p : Pack T O k) (f : Equiv.Perm ↥T) (hf : Uses (O \ used T p.perm) T f) :
    Pack T O (k+1) where
  perm := Fin.cons f p.perm
  allowed := by
    intro i
    cases i using Fin.cases
    · exact fun x => (mem_sdiff.mp (hf x)).1
    exact p.allowed _
  distinct := by
    intro x
    have he : (fun i => (Fin.cons (α := fun _ => Equiv.Perm ↥T) f p.perm i) x) =
        Fin.cons (α := fun _ => ↥T) (f x) (fun i => p.perm i x) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he]
    apply Fin.cons_injective_of_injective _ (p.distinct x)
    rintro ⟨i,hi⟩
    apply (mem_sdiff.mp (hf x)).2
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_played.mpr ⟨x,?_⟩⟩
    change p.perm i x = f x at hi
    rw [hi]

theorem Expands.pack [Fintype V] (h : Expands src dst T O K)
    (he : EqualSides src dst T) (hk : (k:ℝ) ≤ K/10) : Nonempty (Pack T O k) := by
  induction k with
  | zero =>
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun _ _ _ _ => Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    obtain ⟨p⟩ := ih (by linarith)
    obtain ⟨f,hf⟩ := (h.meets he (D := k) (by linarith) (used_bound p.perm)).perm
    exact ⟨p.add f hf⟩

theorem many_matchings [Fintype V] (h : Expands src dst T O K)
    (he : EqualSides src dst T) (hk : 0 ≤ K) :
    Nonempty (Pack T O ⌊K/100⌋₊) :=
  h.pack he ((Nat.floor_le (by positivity)).trans (by linarith))

end LinearCycles.Cascade
end
