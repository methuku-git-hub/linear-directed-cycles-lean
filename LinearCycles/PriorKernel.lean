module

public import LinearCycles.WalkPrediction
public import LinearCycles.ScoreGain
public import LinearCycles.TaxIntervals

/-! A successful predecessor test compares the actual endpoint mass with that from the earlier position. The tax on the last part of the free stretch is retained. -/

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

theorem prior_ratio {A B u v a b g s c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h₁ : -log A + u - a ≤ -log B + v - b + c)
    (h₂ : g + v ≤ u) (h₃ : a - b + c ≤ s) :
    B ≤ exp (s-g) * A := by
  rw [← log_le_log_iff hB (by positivity),log_mul (exp_pos _).ne' hA.ne',log_exp]
  linarith

theorem previous_kernel (ht' : 100 ≤ (t:ℝ)) (ha : α ≤ 1) (hs : p.score = score α)
    (hk : k ≤ i) (hl : l ≤ t^2) (hl' : l ≤ i-k)
    (hh : t^25 ≤ i-k) (hn : i-k ≤ t^50)
    (h₁ : t^100 ≤ (powers t).anchor R - (i+1)) (h₂ : i+1 ≤ (powers t).anchor R)
    (h₃ : (powers t).anchor R ≤ x.length)
    (hm : let U := tiltedWord ht e p R (powers t) w x
          U k ≤ U i + (t:ℝ)^6)
    (hp : ∀ j ≤ i, let D := model ht e p w
      0 < D.saved ((powers t).anchor R-(j+1)) (D.last (part x (j+1) ((powers t).anchor R)))) :
    let D := model ht e p w
    let y := (powers t).anchor R
    D.saved (y-(i+1)) (D.last (part x (i+1) y)) ≤
      exp (score α (i-k-l) - (t:ℝ)^19 - D.tax (part x (k+1) (i+1-l))) *
        D.saved (y-(k+1)) (D.last (part x (k+1) y)) := by
  let D := model ht e p w
  let y := (powers t).anchor R
  have hg := score_gain ht' ha h₁ hh hn hl
  rw [show (powers t).anchor R-(i+1)+(i-k) = y-(k+1) by unfold y; omega,Nat.cast_sub hk] at hg
  have hτ : D.tax (part x (k+1) (i+1-l)) + D.tax (part x (i+1) y) ≤ D.tax (part x (k+1) y) :=
    tax_two (mark (p := p)) (by omega) (by omega) h₂ h₃
  refine prior_ratio (a := p.score (y-(k+1))) (b := p.score (y-(i+1)))
    (c := (powers t).incline*((i:ℝ)-k)+(t:ℝ)^6) (hp k hk) (hp i le_rfl) ?_ hτ ?_
  · change -log (D.saved (y-(k+1)) (D.last (part x (k+1) y))) + D.tax (part x (k+1) y) -
      p.score (y-(k+1)) + (powers t).incline*k ≤
      -log (D.saved (y-(i+1)) (D.last (part x (i+1) y))) + D.tax (part x (i+1) y) -
      p.score (y-(i+1)) + (powers t).incline*i + (t:ℝ)^6 at hm
    linarith only [hm]
  rw [hs]
  unfold y at *
  linarith only [hg]

end LinearCycles.Pieces
end
