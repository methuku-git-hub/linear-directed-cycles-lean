module

public import LinearCycles.ForwardBlock
public import LinearCycles.WalkSnapshot

/-! On trajectories of positive mass, the actual score change pays at most the endpoint ratio times the exponential score for the deleted stretch. -/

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
open Tests
variable {f : ℕ → Observation V → ℝ}

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.score_price (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0)
    (hk : i+1+t+k = a.anchor R) (hj : a.anchor R ≤ R-j) :
    exp (-(level ht e p R a w z i - level ht e p R a w z (i+t))) ≤
      exp (Pieces.score α t) * Pieces.price ht e p w t k (part (List.ofFn z) (i+1) (R-j)) := by
  let D := model ht e p w
  let x := List.ofFn z
  let y := part x (i+1) (a.anchor R)
  let v := part x (i+t+1) (a.anchor R)
  have he : a.anchor R - (i+1) = t+k := by omega
  have he' : a.anchor R - (i+t+1) = k := by omega
  have hu : i+1+(t+k) = a.anchor R := by omega
  have ha : i+1+t = i+t+1 := by omega
  have h₁ : (part x (i+1) (R-j)).take (t+k) = y := by
    have hh := part_part x (by omega : i+1 ≤ R-j) (by omega : t+k ≤ R-j-(i+1)) 0
    simpa only [y,part,hu,Nat.add_zero,List.drop_zero] using hh
  have h₂ : part (part x (i+1) (R-j)) t (t+k) = v := by
    rw [part_part x (by omega) (by omega),hu,ha]
  have h₃ : part y t (t+k) = v := by
    unfold y
    rw [part_part x (by omega) (by omega),hu,ha]
  have ht' : D.tax v ≤ D.tax y := by
    rw [← h₃]
    exact smaller_tax (mark (p := p)) y (by omega) (by
      unfold y
      rw [part_length _ _ (by simp [x]; omega),he])
  have hm : 0 < D.saved (a.anchor R - (i+1)) (D.last y) :=
    s.segment hz (by omega) (by omega) (by omega)
  have hn : 0 < D.saved (a.anchor R - (i+t+1)) (D.last v) :=
    s.segment hz (by omega) (by omega) (by omega)
  rw [he] at hm
  rw [he'] at hn
  change exp (-((-log (D.saved (a.anchor R - (i+1)) (D.last y)) + D.tax y -
    p.score (a.anchor R - (i+1))) - (-log (D.saved (a.anchor R - (i+t+1)) (D.last v)) +
    D.tax v - p.score (a.anchor R - (i+t+1))))) ≤ exp (Pieces.score α t) *
      (D.saved (t+k) (D.last ((part x (i+1) (R-j)).take (t+k))) /
        D.saved k (D.last (part (part x (i+1) (R-j)) t (t+k))))
  rw [h₁,h₂,he,he',s.plan.score_eq,← le_log_iff_exp_le (by positivity),
    log_mul (exp_pos _).ne' (div_pos hm hn).ne',log_exp,log_div hm.ne' hn.ne']
  linarith [score_sub α t k]

end LinearCycles.Pieces
end
