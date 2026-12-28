module

public import LinearCycles.ScoreJump
public import LinearCycles.SegmentAtom

/-! Apply the nested comparison first to the terminal law and then to
each retained segment. Union over all possible shifts of the anchor interval. -/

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

def initialSpike (D : Model (Letters X p) V) (a : Window) (R : ℕ) (J : ℝ)
    (z : Word X p R) := D.surge 1 (a.anchor R) J (D.observed D.test R) (List.ofFn z)

def irregular (D : Model (Letters X p) V) (a : Window) (R : ℕ) (J : ℝ)
    (z : Word X p R) :=
  initialSpike (p := p) D a R J z ∨ ∃ i < a.left, spike (p := p) D a R J i z

theorem union_range {A : Type} [Fintype A] (P : Law A) (f : ℕ → A → Prop)
    {t : ℝ} (h : ∀ i < n, P.prob (f i) ≤ t) :
    P.prob (fun z => ∃ i < n, f i z) ≤ n*t := by
  refine le_trans (b := ∑ i ∈ range n, P.prob (f i)) ?_
    ((sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq (by simp))
  unfold Law.prob
  rw [← P.sum]
  apply P.mono
  intro z
  split
  next he =>
    obtain ⟨i,hi,hz⟩ := he
    exact le_trans (ite_eq_left hz).symm.le
      (single_le_sum (f := fun j => if f j z then (1:ℝ) else 0) (fun j _ => by split <;> norm_num) (mem_range.mpr hi))
  exact sum_nonneg fun j _ => by split <;> norm_num

variable (s : Selected ht e p α ε H C u L b w R) (h : a.fits R) (hJ : 0 < J)
include s h hJ

theorem Selected.initial_spike :
    ((model ht e p w).terminalLaw R).prob (initialSpike (p := p) (model ht e p w) a R J) ≤
      8*(R:ℝ)^C/J := by
  let D := model ht e p w
  have hi : 1 < a.anchor R := by unfold Window.fits at h; unfold Window.anchor; omega
  have hj : a.anchor R < R := by unfold Window.anchor at *; omega
  have hh := D.final_ratio (by decide : 0 < 1) hi hj s.advance.1 s.plan.bounds.small
    hJ s.advance.2.2 ((framed ht e p w).suffix ht _) s.advance.2.1 s.removed
  apply le_of_mul_le_mul_right _ s.removed
  refine hh.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [s.terminal_cost]) hJ.le

theorem Selected.step_spike (hi : i < a.left) :
    ((model ht e p w).terminalLaw R).prob (spike (p := p) (model ht e p w) a R J i) ≤
      32*(R:ℝ)^C/J := by
  let D := model ht e p w
  let m := a.anchor R-(i+1)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Window.bounds h hi.le
  have hu := D.normal_ratio (i := 1) (j := m) (by unfold m; omega) le_rfl
    (fun k hk => s.advance.1 k (lt_of_le_of_lt (Nat.le_of_lt_succ hk) h₃)) s.plan.bounds.small
    hJ ((framed ht e p w).suffix ht _)
  have hv := s.block_cost (Nat.succ_pos i) (show i+1 < a.anchor R by omega) h₂
    (by positivity : 0 ≤ 4/J) (G := D.exceptional 1 m J (D.saved m))
    (fun x => by unfold exceptional; split <;> norm_num) hu
  exact hv.trans_eq (by ring)

theorem Selected.irregular_bound :
    ((model ht e p w).terminalLaw R).prob (irregular (p := p) (model ht e p w) a R J) ≤
      32*(R:ℝ)^(C+1)/J := by
  let D := model ht e p w
  let P := D.terminalLaw R
  have ht := union_range P (spike (p := p) D a R J) (n := a.left) (fun _ hi => s.step_spike h hJ hi)
  refine (P.prob_union _ _).trans ((add_le_add (s.initial_spike h hJ) ht).trans ?_)
  have hl : (a.left:ℝ)+1 ≤ R := by
    unfold Window.fits at h
    exact_mod_cast (show a.left+1 ≤ R by omega)
  rw [← mul_div_assoc,← add_div,pow_succ]
  exact div_le_div_of_nonneg_right (by
    linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (R:ℝ)^C),
      show 0 ≤ (R:ℝ)^C by positivity]) hJ.le

end LinearCycles.Pieces
end
