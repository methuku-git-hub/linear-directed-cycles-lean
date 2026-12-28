module

public import LinearCycles.ProbeCost

/-! Uniform bounds for events near the two ends. The terminal trim is only averaged in the suffix estimate. -/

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

def LocalEnd (D : Model (Letters X p) V) (C B : ℕ) (side : Bool)
    (P : Law T) (G : T → List (Letters X p)) : Prop :=
  ∀ {l : ℕ}, 0 < l → ∀ {F : List (Letters X p) → ℝ}, (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
    ∀ {d : ℝ}, 0 ≤ d → D.keptAvg l F ≤ d → D.keptAvg l F ≤ d^(localDegree C B) →
      P.mean (fun z => probe side l F (G z)) ≤ 2*probeCost C B l d

theorem local_empty (D : Model (Letters X p) V) (C B : ℕ) (side : Bool) :
    LocalEnd D C B side (Law.point ()) (fun _ => []) := by
  intro l hl F hF d hd h₁ h₂
  simpa [probe,hl.ne'] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (probeCost_nn C B l hd)

variable (s : Selected ht e p α ε H C u L b w R)
    (h : Dimensions α ε C B R) (hb : 0 < B) (hl : 0 < l)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hd : 0 ≤ d)
    (h₁ : (model ht e p w).keptAvg l F ≤ d)
    (h₂ : (model ht e p w).keptAvg l F ≤ d^(localDegree C B))

include s h hb hl hF hd h₁ h₂

theorem Selected.local_left (j : Fin ((cutWindow B R).right+1)) :
    (cutLaw ht e p R (cutWindow B R) w).mean (fun z => probe true l F (cutWord j z)) ≤
      probeCost C B l d := by
  by_cases hh : l < R
  · exact h.charge hb s.pos hd (s.direct_probe h.short hF (by positivity) h₂ j true)
      (s.left_end h.base.2 h.short h.log_small hl hh hF hd h₁ j)
  refine le_trans (Law.mono _ (g := fun _ => 0) ?_) ((Law.mean_const _ _).trans_le (probeCost_nn C B l hd))
  intro z
  simp only [probe,cut_length]
  rw [ite_eq_right (by have := s.pos; omega)]

theorem Selected.local_right :
    cutMean ht e p R (cutWindow B R) w (probe false l F) ≤ probeCost C B l d := by
  unfold cutMean
  by_cases hh : l < R
  · apply h.charge hb s.pos hd _ (s.right_end h.base.2 h.short hl hh hF hd h₁)
    exact (Law.mono _ (g := fun _ => 8*(R:ℝ)^(C+1)*(2*d^(localDegree C B)))
      (fun j => s.direct_probe h.short hF (by positivity) h₂ j false)).trans_eq (Law.mean_const _ _)
  refine le_trans (Law.mono _ (g := fun _ => 0) ?_) ((Law.mean_const _ _).trans_le (probeCost_nn C B l hd))
  intro j
  refine (Law.mono _ (g := fun _ => 0) ?_).trans_eq (Law.mean_const _ _)
  intro z
  simp only [probe,cut_length]
  rw [ite_eq_right (by have := s.pos; omega)]

end LinearCycles.Pieces
end
