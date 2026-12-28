module

public import LinearCycles.LocalEnds

/-! A high tag at a prescribed distance from a cut is a test of the inner end of a short word. -/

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

def largeMark (q : ℕ) (x : List (Letters X p)) :=
  flag (large (mark (p := p)) q) x

def innerMark (side : Bool) (q : ℕ) (x : List (Letters X p)) :=
  probe (!side) 1 (largeMark q) x

omit [Fintype V] in
theorem mark_unit (q : ℕ) (x : List (Letters X p)) :
    0 ≤ largeMark q x ∧ largeMark q x ≤ 1 := by
  unfold largeMark flag
  split <;> norm_num

omit [Fintype V] in
theorem inner_unit (side : Bool) (q : ℕ) (x : List (Letters X p)) :
    0 ≤ innerMark side q x ∧ innerMark side q x ≤ 1 :=
  probe_unit (mark_unit q) _ _ _

theorem Selected.one_mark (s : Selected ht e p α ε H C u L b w R)
    (hq : 1 ≤ m₀) :
    (model ht e p w).keptAvg 1 (largeMark m₀) ≤ 2/(m₀:ℝ)^b := by
  let D := model ht e p w
  have h₁ := (s.ready s.valid).one
  have he := flag_avg D.law h₁ (large (mark (p := p)) m₀)
  change avg D.law 1 (fun x => weight D.test x * largeMark m₀ x) =
    D.sigma 1 * D.law.prob (large (mark (p := p)) m₀) at he
  rw [keptAvg,he,D.sigma_one h₁,one_mul,div_one]
  have hp := tag_tail p.prob s.plan.bounds.dyadic (le_trans (by decide) s.plan.bounds.exp) hq
  rw [← s.plan.power]
  refine le_trans (le_of_eq ?_) hp
  exact second_avg _ p.tags (fun t => if large sizeOfMark m₀ t then 1 else 0)

theorem Selected.inner_mark (s : Selected ht e p α ε H C u L b w R)
    (hq : 1 ≤ m₀) (hl : l < R) (side : Bool) :
    (model ht e p w).keptAvg l (innerMark side m₀) ≤ 4/(m₀:ℝ)^b := by
  refine (s.kept_probe (mark_unit m₀) (by positivity) (s.one_mark hq) hl (!side)).trans_eq ?_
  ring

def markRange (R q : ℕ) := Icc 1 (min (q^10+2) (R-1))

def markCount (R : ℕ) (side : Bool) (q : ℕ) (x : List (Letters X p)) :=
  ∑ l ∈ markRange R q, probe side l (innerMark side q) x

omit [Fintype V] in
theorem count_nn (R : ℕ) (side : Bool) (q : ℕ) (x : List (Letters X p)) :
    0 ≤ markCount R side q x :=
  sum_nonneg fun _ _ => (probe_unit (inner_unit _ _) _ _ _).1

end LinearCycles.Pieces
end
