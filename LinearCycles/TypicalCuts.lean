module

public import LinearCycles.SpikeProbability

/-! Outside an explicit probability of at most R to the minus ten,
the tilted scores have controlled upward steps and a large net increase. -/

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
variable {J : ℝ}

def jump (a : Window) (J : ℝ) := log J + 2 + a.incline
def net (a : Window) (J : ℝ) :=
  a.incline*a.left - (log 2 + 1 + log J + 2*((a.right:ℝ)+2))

theorem prob_support {A : Type} [Fintype A] (P : Law A) {E F : A → Prop}
    (h : ∀ z, P.mass z ≠ 0 → E z → F z) : P.prob E ≤ P.prob F := by
  rw [Law.prob_sum,Law.prob_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : P.mass z = 0
  · simp [hz]
  by_cases he : E z
  · simp [he,h z hz he]
  simp only [ite_eq_right he]
  split <;> first | exact le_rfl | exact P.nonneg _

def ratioLimit (R C : ℕ) := (R:ℝ)^(C+12)

theorem ratio_positive (C : ℕ) (hr : 0 < R) : 0 < ratioLimit R C := by
  unfold ratioLimit
  positivity

variable (s : Selected ht e p α ε H C u L b w R) (h : a.fits R)
include s h

theorem Selected.regular (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0)
    (hJ : 0 < J) (hh : ¬ irregular (p := p) (model ht e p w) a R J z) :
    good (scores (level ht e p R a w) a.incline) a.left (jump a J) (net a J) z := by
  constructor
  · intro i hi
    have he := s.anchor_step h hz hi hJ (fun hv => hh (Or.inr ⟨i,hi,hv⟩))
    unfold jump scores tilt
    push_cast
    linarith
  have he := s.anchor_start hz h hJ (fun hv => hh (Or.inl hv))
  have hl := s.floor_level h hz le_rfl
  unfold net scores tilt
  push_cast
  linarith

theorem Selected.exception :
    let J := ratioLimit R C
    let Y := scores (level ht e p R a w) a.incline
    ((model ht e p w).terminalLaw R).prob (fun z => ¬good Y a.left (jump a J) (net a J) z) ≤
      1/(R:ℝ)^10 := by
  have hJ := ratio_positive C s.pos
  refine le_trans ?_ ((s.irregular_bound h hJ).trans ?_)
  · exact prob_support _ fun z hz hn => Classical.byContradiction (fun he => hn (s.regular h hz hJ he))
  have hr := s.scale.2
  have hu : (32:ℝ) ≤ R := by exact_mod_cast (show 32 ≤ R by omega)
  have hp : (0:ℝ) < R := by linarith
  unfold ratioLimit
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = 32*(R:ℝ)^(C+11) := by rw [pow_add,pow_add]; ring
    _ ≤ (R:ℝ)*(R:ℝ)^(C+11) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := (pow_succ' _ (C+11)).symm

end LinearCycles.Pieces
end
