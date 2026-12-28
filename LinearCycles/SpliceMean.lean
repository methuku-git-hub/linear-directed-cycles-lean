module

public import LinearCycles.JoinDensity
public import LinearCycles.RetainedMean
public import LinearCycles.RotatedRisk
public import LinearCycles.Crossing

/-! Normalized comparison for the actual terminal cut followed backwards through a retained block and an independent free stretch. -/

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
variable {g : Aut X}

theorem kept_join (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) (J : p.sizes)
    {a m : ℕ} {y : List (Letters X p)} {F : List (Letters X p) → ℝ}
    (hp : 0 < J.val) (hF : ∀ x, 0 ≤ F x)
    (ha : 0 < (model ht e p w).sigma (a+m)) (hy : 0 < weight (model ht e p w).test y) :
    let D := model ht e p w
    D.keptAvg a (fun x => D.keptAvg m (fun z => afterJoin ht e p w J F x z y)) ≤
      (joinCost p J)^2 * D.prediction (a+m) F y := by
  let D := model ht e p w
  have hv : 0 < D.sigma a * D.sigma m := ha.trans_le (by
    simpa only [sigma,Nat.add_sub_cancel_left] using total_upper D.law D.test_unit
      (by omega : a ≤ a+m))
  dsimp only
  rw [kept_pair,div_le_iff₀ hv,mul_comm _ (D.sigma a * D.sigma m)]
  exact join_density ht e p w J hp hF ha hy

def spliceRisk (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (R t k m : ℕ) (g : Aut X) (i : ℕ) (z : Word X p R) :=
  let D := model ht e p w
  let F := missing (tiltedWord ht e p R (powers t) w) (t^25) (t^50) ((t:ℝ)^6) i
  let y := turn (rotate g) (part (List.ofFn z) (i+1) k)
  if m ≤ i+1 then
    D.keptAvg (i+1-m) (fun x => D.keptAvg m (fun r => afterJoin ht e p w J F x r y))
  else 0

variable (s : Selected ht e p α ε H C u L b w R)
    (J : p.sizes) (hp : 0 < J.val)
include s hp

theorem Selected.splice_point (hi : i+1 < k) (hk : k ≤ R) (hg : g • e = e)
    (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0) :
    spliceRisk ht e p w J R t k m g i z ≤
      (joinCost p J)^2 * rotatedRisk ht e p R (powers t) w (t^25) (t^50) ((t:ℝ)^6) k g i z := by
  let D := model ht e p w
  let F := missing (tiltedWord ht e p R (powers t) w) (t^25) (t^50) ((t:ℝ)^6) i
  let y := turn (rotate g) (part (List.ofFn z) (i+1) k)
  have he : 0 < weight D.test y := by
    unfold y
    rw [turn_weight _ (preserved ht e p w g hg).test]
    exact (weight_mem D.test_unit _).1.lt_of_ne
      (D.terminal_part s.pos s.removed hz hi.le hk (by omega)).1.symm
  have hF : ∀ x, 0 ≤ F x := by intro x; unfold F Cuts.missing; split <;> norm_num
  unfold spliceRisk rotatedRisk
  dsimp only
  split
  next hm =>
    have hh : 0 < D.sigma (i+1-m+m) := (s.advance.1 _ (by omega)).1
    have hx := kept_join ht e p w J hp hF hh he
    dsimp only at hx
    rw [Nat.sub_add_cancel hm] at hx
    exact hx
  exact mul_nonneg (sq_nonneg _) (D.prediction_nonneg _ hF _)

end LinearCycles.Pieces
end
