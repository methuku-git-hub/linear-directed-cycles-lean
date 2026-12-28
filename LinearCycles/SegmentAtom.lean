module

public import LinearCycles.OrbitBound
public import LinearCycles.CutRegularity

/-! The terminal conditioning loss on a fixed block is polynomial.
An interior pair at long separation therefore has exponentially small atoms. -/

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

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.terminal_cost :
    let D := model ht e p w
    D.provisional R ≤ 2*(R:ℝ)^C*D.removed R := by
  let D := model ht e p w
  obtain ⟨hp,he⟩ := s.live.2
  have hr := s.pos
  have ht : 1 ≤ 2*(R:ℝ)^C*D.debit hp := by
    unfold hazardScale at he
    have hu : 1/(R:ℝ)^C < D.debit hp * 2 := (div_lt_iff₀ (by norm_num)).mp he
    linarith [(div_lt_iff₀ (by positivity)).mp hu]
  change D.provisional R ≤ _ * D.removed R
  rw [D.removed_eq s.pos hp]
  linarith [mul_le_mul_of_nonneg_right ht hp.le]

theorem Selected.block_cost (hi : 0 < i) (hj : i < j) (hj' : j ≤ R)
    {G : List (Letters X p) → ℝ} {t : ℝ} (hp : 0 ≤ t) (hG : ∀ x, 0 ≤ G x)
    (hg : let D := model ht e p w
          avg D.law (j-i) (insertTest D.test G) ≤ D.sigma (j-i)*t) :
    ((model ht e p w).terminalLaw R).mean (fun z => G (part (List.ofFn z) i j)) ≤
      8*(R:ℝ)^C*t := by
  have hh := (model ht e p w).terminal_test hi hj hj' s.advance.1 s.plan.bounds.small
    s.advance.2.2 s.removed hp hG hg
  apply le_of_mul_le_mul_right _ s.removed
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_right s.terminal_cost hp])

theorem Selected.segment_atom (hi : 0 < i) (hj : i < j) (hj' : j ≤ R)
    (hl : Long α (j-i)) (v y : V) :
    stationary X ((model ht e p w).terminalLaw R) (vertex ht e p R i) (vertex ht e p R j) v y ≤
      8*(R:ℝ)^C*exp (-(α*(j-i:ℕ))/100) := by
  let D := model ht e p w
  have hh := Model.atom (framed ht e p w) ht (tag_data ht e w s.plan.bounds) hl
    (fun k hk => s.advance.1 k (by omega)) s.plan.bounds.small
  unfold vertex
  rw [segment_orbit ht e p R _ hj.le]
  apply s.block_cost hi hj hj' (G := pairValue D X e v y) (exp_pos _).le
    (fun _ => pair_nonneg _ _ _ _ _)
  exact orbit_bound D (j-i) X e v y ht (fun a => (hh a).trans_eq (mul_comm _ _))

end LinearCycles.Pieces
end
