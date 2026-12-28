module

public import LinearCycles.MarkBudget
public import LinearCycles.JoinSpacing
public import LinearCycles.LocalFresh

/-! Sum the cost of all scales and offsets in one direction. The bound is uniform in the terminal length and the starting cut. -/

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

theorem LocalEnd.mark (h : LocalEnd (model ht e p w) C B side P G)
    (s : Selected ht e p α ε H C u L b w R) (hb : 21*localDegree C B ≤ b)
    (hq : 1 ≤ m₀) :
    P.mean (fun z => markCount R side m₀ (G z)) ≤ 96*localFactor C B*(1/(m₀:ℝ)^1) := by
  unfold markCount
  rw [Law.sum]
  refine le_trans (sum_le_sum fun l hl => ?_) (mark_total C B R hq)
  have hi := mem_Icc.mp hl
  have hh := s.inner_mark hq (by have := hi.2.trans (min_le_right _ _); omega : l < R) side
  have he := mark_rate hb hq
  exact h hi.1 (inner_unit side m₀) (by positivity) (hh.trans he.1) (hh.trans he.2)

theorem LocalEnd.near (h : LocalEnd (model ht e p w) C B side P G)
    (s : Selected ht e p α ε H C u L b w R) (hb : 21*localDegree C B ≤ b) :
    P.mean (fun z => nearMarks R side (G z)) ≤ localFactor C B*ε := by
  have hs := s.plan.bounds
  have ha := hs.alpha
  have ht := hs.total
  have hf : 0 ≤ localFactor C B := by linarith [factor_big C B]
  unfold nearMarks
  rw [Law.sum]
  refine le_trans (sum_le_sum fun i hi => h.mark s hb (hs.start.trans (hs.minimum i hi).le)) ?_
  rw [← Finset.mul_sum,mul_comm (96:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hf
  have hd := dyadic_sum (by decide : 1 ≤ 1) hs.dyadic hs.start (fun i hi => (hs.minimum i hi).le)
  have hg : 0 ≤ tailCharge α p.cutoff ((p.radius+3)^2) := by unfold tailCharge; positivity
  have hu : 0 ≤ 1/(shortEnd u:ℝ) := by positivity
  have hh : 0 ≤ 1/(H:ℝ) := by positivity
  rw [pow_one,show 2/(H:ℝ) = 2 * (1/(H:ℝ)) by ring] at hd
  linarith

end LinearCycles.Pieces
end
