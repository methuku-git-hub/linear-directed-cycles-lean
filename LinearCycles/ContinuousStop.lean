module

public import LinearCycles.ContinuousTest
public import LinearCycles.TerminalWord

/-! Survival removes the need for any extension of conditional
continuity beyond the first certain hazard. -/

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

variable (h : Trial ht e p α ε H C u L b)
include h

theorem Trial.chance_cont (hw : w ∈ domain (Edge X)) (i : ℕ)
    (hy : survival (chance ht e p C w) i ≠ 0) :
    ContinuousWithinAt (fun q => chance ht e p C q i) (domain (Edge X)) w := by
  have hh := (h.ready hw).advance (h.active hw hy) hy
  exact chance_cont_aux hw (earlier_cont hw hh.1) hh.2.1 C

theorem Trial.mass_cont (i : ℕ) :
    ContinuousOn (fun q => stop (chance ht e p C q) i) (domain (Edge X)) :=
  stop_cont (fun _ _ j => chance_bounds j) (fun _ hw => h.chance_cont hw) i

omit h

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.removed : 0 < (model ht e p w).removed R :=
  (model ht e p w).removed_pos s.pos s.advance.2.1 s.debit_pos

theorem Selected.earlier : Earlier ht e p w R := earlier_cont s.valid s.advance.1

theorem Selected.through : Earlier ht e p w (R+1) := next_cont s.valid s.earlier s.advance.2.1

theorem Selected.removed_cont :
    ContinuousWithinAt (fun q => (model ht e p q).removed R) (domain (Edge X)) w :=
  (provisional_cont s.valid s.earlier).sub (sigma_cont s.valid s.through (Nat.lt_succ_self R))

theorem Selected.terminal_cont (z : Fin R → Letters X p) :
    ContinuousWithinAt (fun q => ((model ht e p q).terminalLaw R).mass z) (domain (Edge X)) w := by
  let D := model ht e p
  let F (q) := (raw (D q).law R).mass z * (D q).reject (List.ofFn z) / (D q).removed R
  have hp := pre_cont s.valid s.earlier (x := List.ofFn z) List.length_ofFn
  have hw := weight_cont s.through (x := List.ofFn z) (by simp)
  have hf : ContinuousWithinAt F (domain (Edge X)) w :=
    ((raw_cont s.valid ht e p z).mul (hp.sub hw)).div s.removed_cont s.removed.ne'
  apply hf.congr_of_eventuallyEq _ ((D w).terminal_density s.pos s.removed z)
  filter_upwards [s.removed_cont.tendsto.eventually (lt_mem_nhds s.removed)] with q hq
  exact (D q).terminal_density s.pos hq z

theorem Selected.score (z : Fin R → Letters X p) (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0) :
    let D := model ht e p w
    (-log (D.observed D.test R (D.last (List.ofFn z)))) + D.tax (List.ofFn z) < Pieces.score α R + 1 := by
  have hh := (model ht e p w).terminal_score s.pos s.advance.2.1 s.debit_pos hz
  rw [← s.plan.score_eq]
  exact hh

end LinearCycles.Pieces
end
