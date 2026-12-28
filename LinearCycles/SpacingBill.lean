module

public import LinearCycles.NearBudget

/-! Bound the spacing part of the early loss in the original order of sampling, with no conditioning on the random lengths. -/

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

theorem Selected.fresh_near (s : Selected ht e p α ε H C u L b w R)
    (hb : 21*localDegree C B ≤ b) (hn : n < R) :
    (model ht e p w).keptAvg n (nearMarks R false) ≤ localFactor C B*ε := by
  rw [← fresh_mean _ (s.advance.1 _ hn).1]
  exact LocalEnd.near (s.local_fresh hn B false) s hb

theorem Selected.spacing_bill (s : Selected ht e p α ε H C u L b w R)
    (h : Dimensions α ε C B R) (hB : 0 < B) (hb : 21*localDegree C B ≤ b)
    (h₁ : LocalEnd (model ht e p w) C B true P G)
    (h₂ : LocalEnd (model ht e p w) C B false P G)
    (j : Fin ((cutWindow B R).right+1)) (hg : g • e = e) :
    bill ht e p w R (cutWindow B R) j g P G
      (freeMean (model ht e p w) (fun _ => spacingLoss R)) ≤ 4*(localFactor C B*ε) := by
  let D := model ht e p w
  let c := localFactor C B*ε
  have hc : 0 ≤ c := mul_nonneg (by linarith [factor_big C B]) s.plan.bounds.eps
  have ha := h.short
  unfold Window.short at ha
  have hm (i : Fin ((cutWindow B R).left+1)) (r y : List (Letters X p)) :
      freeMean D (fun _ => spacingLoss R) i.val r y ≤
        c + nearMarks R true r + nearMarks R false r + nearMarks R true y := by
    unfold freeMean
    split
    · have hn : i.val+1-r.length < R := by have := i.isLt; omega
      have hp := (s.advance.1 _ hn).1
      simp only [spacingLoss,kept_plus,D.kept_const hp]
      exact add_le_add_left (add_le_add_left (add_le_add_left (s.fresh_near hb hn) _) _) _
    exact add_nonneg (add_nonneg (add_nonneg hc (nearMarks_nn _ _ _)) (nearMarks_nn _ _ _))
      (nearMarks_nn _ _ _)
  unfold bill
  refine le_trans (Law.mono _ fun z => P.mono fun r => hm z.1 (G r) (rotated g j z)) ?_
  simp only [Law.plus,Law.mean_const]
  have ht₁ := h₁.near s hb
  have ht₂ := h₂.near s hb
  have ht₃ := LocalEnd.near (s.future_left h hB j hg) s hb
  unfold c
  linarith only [ht₁,ht₂,ht₃]

end LinearCycles.Pieces
end
