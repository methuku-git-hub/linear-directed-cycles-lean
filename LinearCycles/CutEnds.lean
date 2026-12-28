module

public import LinearCycles.RightBlock

/-! A single error term for local tests after the initial cut or just before the uniformly chosen final cut. -/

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
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}

def localCost (C R l t : ℕ) (η : ℝ) :=
  8*η + (2*l*((C:ℝ)+3)*log R + 1)/(t:ℝ)

def cutMean (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (F : List (Letters X p) → ℝ) :=
  (Tests.flat (Fin (a.right+1))).mean (fun j =>
    (cutLaw ht e p R a w).mean (fun z => F (cutWord j z)))

theorem right_average (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (F : List (Letters X p) → ℝ) :
    cutMean ht e p R a w F =
      (cutLaw ht e p R a w).mean (fun z => ∑ j : Fin (a.right+1), F (cutWord j z)) /
        ((a.right+1:ℕ):ℝ) := by
  rw [cutMean,Law.mean,Law.sum,div_eq_inv_mul]
  simp only [Tests.flat,Fintype.card_fin,Finset.mul_sum]

variable (s : Selected ht e p α ε H C u L b w R)
    (ht' : 10^24 ≤ (t:ℝ)) (hs : (powers t).short R) (hlog : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (hl : 0 < l) (hl' : l < R) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hη : 0 ≤ η) (hf : (model ht e p w).keptAvg l F ≤ η)
include s ht' hs hl hl' hF hη hf
include hlog in
theorem Selected.left_end (j : Fin ((powers t).right+1)) :
    (cutLaw ht e p R (powers t) w).mean (fun z => probe true l F (cutWord j z)) ≤
      localCost C R l t η := by
  have hh := s.left_block ht' hs hlog hl hl' hF hη hf j
  have hp : 0 < (t:ℝ) := by linarith
  unfold localCost
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [hh]

theorem Selected.right_end :
    cutMean ht e p R (powers t) w (probe false l F) ≤ localCost C R l t η := by
  let a := powers t
  let n := a.right+1
  have ht₀ : 0 < (t:ℝ) := by linarith
  have hn : t ≤ n := (Nat.le_self_pow (by decide : (30:ℕ) ≠ 0) t).trans (Nat.le_succ _)
  have hx : (t:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 < (n:ℝ) := ht₀.trans_le hx
  have hr : 0 ≤ log (R:ℝ) := log_nonneg (by exact_mod_cast s.pos)
  have hh := s.cut_count (Window.fits_short hs) hl hl' hF hη hf
    (fun _ => backSet a l R) (fun _ => back_size _) (fun _ _ => back_valid)
  rw [right_average]
  refine le_trans (div_le_div_of_nonneg_right
    (le_trans (Law.mono _ fun z => right_sum hl hF z) hh) hu.le) ?_
  have he := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*l*((C:ℝ)+3)*log R) ht₀ hx
  have hv : 0 ≤ 1/(t:ℝ) := by positivity
  unfold localCost
  rw [add_div,add_div,show 8*(n:ℝ)*η / n = 8*η by field_simp]
  linarith

end LinearCycles.Pieces
end
