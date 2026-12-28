module

public import LinearCycles.BothCuts

/-! Aggregate the information charges across both joins, summing all pairs of external endpoints. -/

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

variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}
variable {K₁ K₂ : Kernel V} {q₀ : ℕ} {o v₀ y₀ : V}
variable {J : p.sizes} {z' : List (Letters X p)}

def bothSum (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (U : V → Finset V) (g : Aut X) (x r y : List (Letters X p)) :=
  ∑ i ∈ Finset.range x.length, ∑ j ∈ Finset.range y.length,
    bothCuts ht e p w U g i (j+1) (x.length-i+r.length+(j+1)) x r y

theorem bothSum_nn (x r y : List (Letters X p)) : 0 ≤ bothSum ht e p w U g x r y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => both_nn _ _ _ _ _ _

theorem both_le (hi : i < x.length) (hj : j < y.length) (r : List (Letters X p)) :
    bothCuts ht e p w U g i (j+1) (x.length-i+r.length+(j+1)) x r y ≤
      bothSum ht e p w U g x r y := by
  let F := fun i j => bothCuts ht e p w U g i (j+1) (x.length-i+r.length+(j+1)) x r y
  have hn (i j) : 0 ≤ F i j := both_nn _ _ _ _ _ _
  exact le_trans (single_le_sum (f := F i) (fun _ _ => hn i _) (mem_range.mpr hj))
    (single_le_sum (f := fun i => ∑ j ∈ Finset.range y.length, F i j)
      (fun _ _ => sum_nonneg fun _ _ => hn _ _) (mem_range.mpr hi))

theorem Selected.both_sum (s : Selected ht e p α ε H C u L b w R)
    (hl : l < R) (hm : m < R) (hk : k < R)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (g : Aut X) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m fun r => D.keptAvg k (bothSum ht e p w U g x r)) ≤
      (R:ℝ)^2*(16*d) := by
  let D := model ht e p w
  let F := fun i j => bothCuts ht e p w U g i (j+1) (l-i+m+(j+1))
  have hd := (Nat.cast_nonneg _).trans (hu e)
  have he : D.keptAvg l (fun x => D.keptAvg m fun r => D.keptAvg k (bothSum ht e p w U g x r)) =
      D.keptAvg l (fun x => D.keptAvg m fun r => D.keptAvg k fun y =>
        ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range k, F i j x r y) := by
    refine D.kept_congr fun x hx => D.kept_congr fun r hr => D.kept_congr fun y hy => ?_
    rw [bothSum,hx,hr,hy]
  refine he.trans_le ?_
  simp only [kept_sum_right]
  refine le_trans (b := ∑ _i ∈ Finset.range l, ∑ _j ∈ Finset.range k, 16*d)
    (sum_le_sum fun i hi => sum_le_sum fun j hj =>
      s.both_cuts (mem_range.mp hi) hl hm (Nat.succ_pos _) (mem_range.mp hj) hk hu g _) ?_
  rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,sq,← mul_assoc]
  gcongr

end LinearCycles.Pieces
end
