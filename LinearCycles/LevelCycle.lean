module

public import LinearCycles.Levels

/-! Cyclic trimming with local levels. Only the turns in I need control over repeated vertices. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Finset
open scoped Classical

variable {V : Type} {X : Digraph V} {x y z : V} {m k r b : ℕ}

theorem level_cycle [Fintype V] (γ : ℝ) (b : ℕ) (hm : 4 ≤ m)
    (A : Fin m → Levels V) (u : Fin m → V)
    (walk : ∀ i, (A i).link X (u i) (u (finRotate m i)))
    (sep : Separated (fun i => (A i).vertices))
    (R : ℕ) (hR : 16 ≤ R) (I : Finset (Fin m))
    (size : γ * Fintype.card V ≤ 4 * (I.card : ℝ) * R)
    (good : ∀ i ∈ I, (A i).Protected (A ((finRotate m).symm i)).vertices
        (A (finRotate m i)).vertices (R/4) b) :
    ∃ C : Cycle X, γ / (32 * (b + 1 : ℝ)) * Fintype.card V ≤ C.length := by
  choose l hl using fun i => Levels.piece (walk i)
  obtain ⟨C,x,t,hp,_,hc,_⟩ := trim hm X (fun i => (A i).edge X)
    _ (fun _ _ _ h => h.1) sep ⟨u,l,hl⟩
  have h : I.card * R ≤ 8 * (b+1) * C.length := by
    rw [hc, ← smul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    apply le_trans (b := ∑ i ∈ I, 8 * (b+1) * (t i).dropLast.length)
    · refine sum_le_sum fun i hi => ?_
      have h₁ : x i ∈ (A ((finRotate m).symm i)).vertices := by
        simpa only [Equiv.apply_symm_apply] using (hp ((finRotate m).symm i)).finish
      have h₂ := (good i hi).contribution h₁ (hp _).start (hp i)
      rw [mul_assoc]
      omega
    exact sum_le_sum_of_subset (subset_univ _)
  have hr : (I.card : ℝ) * R ≤ 8 * (b+1 : ℝ) * C.length := by exact_mod_cast h
  refine ⟨C,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [size,hr]

end LinearCycles
end
