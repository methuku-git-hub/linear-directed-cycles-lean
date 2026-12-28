module

public import LinearCycles.TripleCost
public import LinearCycles.CrossLayouts
public import LinearCycles.FillMean

/-! Transfer the bound at fixed offsets back to the actual dependent lengths. Only the fresh suffix loses a factor of two. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}
variable {P : Law T} {G : T → List (Letters X p)} {D : Model (Letters X p) V}
variable {side : Bool}
variable {J : p.sizes} {y z' r' : List (Letters X p)} {m₀ : ℕ}
variable {j₁ : Fin ((cutWindow B R).right+1)}
open Geometry
variable {Y₀ : List (Letters X p) → V} {S₀ : List (Letters X p) → Finset V}
variable {i₀ : Pair p.radius}
variable {A : Type} [Fintype A] {Q : Law A} {G' : A → List (Letters X p)}
variable {l₁ l₂ l₃ : ℕ}
variable {v₁ : Bool × ℕ × ℕ × ℕ}

theorem Selected.layout_bill (s : Selected ht e p α ε H C u L b w R)
    (h : Dimensions α ε C B R) (hB : 0 < B)
    (hm : ∀ side, LocalEnd (model ht e p w) C B side P G)
    (j : Fin ((cutWindow B R).right+1)) (hg : g • e = e)
    (hn : p.cutoff ≤ n) (hv : v₁ ∈ layouts R n) :
    bill ht e p w R (cutWindow B R) j g P G
      (freeMean (model ht e p w) (fun _ => fare ht e p w n v₁)) ≤ 2*crossCost p α C B n := by
  let D := model ht e p w
  obtain ⟨hs,h₁,h₂,h₃⟩ := (mem_filter.mp hv).2
  have ht₁ := s.triple_cost (hm v₁.1) (s.future_left h hB j hg) hn hs h₁ h₂ h₃
  have ha := h.short
  unfold Window.short at ha
  let F := fun (r y x : List (Letters X p)) => twoPieces ht e p w n v₁.1 v₁.2.2.1 v₁.2.2.2 x r y
  have hf (i : Fin ((cutWindow B R).left+1)) (r y : List (Letters X p)) :
      freeMean D (fun _ => fare ht e p w n v₁) i.val r y ≤ 2*D.keptAvg v₁.2.1 (F r y) := by
    have he (x) : 0 ≤ F r y x ∧ F r y x ≤ 1 := two_unit _ _ _ _ _ _ _ _ _ _ _
    have hp := D.kept_nn v₁.2.1 (F := F r y) (fun x => (he x).1)
    unfold freeMean
    split
    · exact s.kept_probe he hp le_rfl (by have := i.isLt; omega) false
    exact mul_nonneg (by norm_num) hp
  unfold bill
  refine le_trans (Law.mono _ fun z => P.mono fun r => hf z.1 (G r) (rotated g j z)) ?_
  simp only [Law.scale]
  exact mul_le_mul_of_nonneg_left ht₁ (by norm_num)

theorem free_sum {I : Type} (D : Model (Letters X p) V) (U : Finset I)
    (F : I → List (Letters X p) → List (Letters X p) → List (Letters X p) → ℝ)
    (i : ℕ) (r y : List (Letters X p)) :
    freeMean D (fun _ x r y => ∑ a ∈ U, F a x r y) i r y =
      ∑ a ∈ U, freeMean D (fun _ => F a) i r y := by
  unfold freeMean
  split
  · exact D.kept_sum _ _ (fun a x => F a x r y)
  simp

end LinearCycles.Pieces
end
