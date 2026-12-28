module

public import LinearCycles.LocalRate
public import LinearCycles.WordGuess

/-! Direct domination for a local test and a uniform choice of the less expensive of the two bounds. -/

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

omit [Fintype V] in
theorem rotated_one (j : Fin (a.right+1)) (z : CutWord X p R a) :
    rotated 1 j z = cutWord j z := by
  unfold rotated
  cases cutWord j z with
  | nil => rfl
  | cons x xs =>
    change (((((1 : Aut X) • x.1.1.1,(1 : Aut X) • x.1.1.2),(1 : Aut X)*x.1.2),x.2) :: xs) =
      x :: xs
    simp

def probeCost (C B l : ℕ) (d : ℝ) := localFactor C B * ((l:ℝ)+1) * d

theorem probeCost_nn (C B l : ℕ) (hd : 0 ≤ d) : 0 ≤ probeCost C B l d := by
  unfold probeCost localFactor
  positivity

theorem Selected.direct_probe (s : Selected ht e p α ε H C u L b w R)
    (hs : a.short R) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hη : 0 ≤ η)
    (hf : (model ht e p w).keptAvg l F ≤ η)
    (j : Fin (a.right+1)) (side : Bool) :
    (cutLaw ht e p R a w).mean (fun z => probe side l F (cutWord j z)) ≤
      8*(R:ℝ)^(C+1)*(2*η) := by
  have hh := s.cut_spend hs j (g := 1) (one_smul _ _) (by positivity : 0 ≤ 2*η)
    (fun _ => probe side l F) (fun _ x => (probe_unit hF side l x).1)
    (fun i _ => s.kept_probe hF hη hf (by have := s.pos; omega) side)
  simpa only [rotated_one] using hh

theorem Dimensions.base (h : Dimensions α ε C B R) :
    2 ≤ cutRoot B R ∧ (10:ℝ)^24 ≤ cutRoot B R := by
  exact ⟨le_trans (by norm_num) h.large, by
    exact_mod_cast le_trans (by norm_num : 10^24 ≤ (10^24:ℕ)^10) h.large⟩

theorem Dimensions.charge (h : Dimensions α ε C B R) (hb : 0 < B) (hr : 0 < R)
    (hd : 0 ≤ d)
    (direct : c ≤ 8*(R:ℝ)^(C+1)*(2*d^(localDegree C B)))
    (block : c ≤ localCost C R l (cutRoot B R) d) :
    c ≤ probeCost C B l d := by
  rcases le_total ((cutRoot B R:ℝ)*d^2) 1 with hm|hm
  · exact direct.trans (local_direct (root_inverse hb h.base.1).le hd le_rfl hm)
  exact block.trans (local_shifted hr (le_trans (by decide) h.base.1) (root_upper hb) hd le_rfl hm)

omit [Fintype V] in
theorem cut_length (j : Fin (a.right+1)) (z : CutWord X p R a) :
    (cutWord j z).length = R-j.val-(z.1.val+1) := by
  unfold cutWord
  rw [part_length _ _ (by rw [List.length_ofFn]; omega)]

end LinearCycles.Pieces
end
