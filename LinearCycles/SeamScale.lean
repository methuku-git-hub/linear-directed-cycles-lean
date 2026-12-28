module

public import LinearCycles.MiddleReduction
public import LinearCycles.ListSplit

/-! Choose the length scale before seeing the graph, with enough room for the dyadic tag, logarithmic costs and the required final tolerance. -/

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
variable {z₀ : ℕ}

structure SeamScale (H C b B R : ℕ) (ξ : ℝ) : Prop where
  start : H ≤ shortWindow b C (cutRoot B R)
  size : 32 ≤ shortWindow b C (cutRoot B R)
  logarithm : log (ratioLimit R C) ≤ (shortWindow b C (cutRoot B R):ℝ)
  small : 9/(cutRoot B R:ℝ) ≤ ξ/2

theorem seam_large (H C : ℕ) (hb : 0 < b) (hB : 0 < B) (hx : 0 < ξ) :
    ∀ᶠ R in atTop, SeamScale H C b B R ξ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (18/ξ)
  filter_upwards [eventually_ge_atTop 1,nested_large C hb hB H,nested_large C hb hB 32,
    nested_large C hb hB ((4*(C+12)*spliceDegree b C B)^2),root_large hB M] with R hr hh hz hl ht'
  refine ⟨hh,hz,nested_log hb hB rfl hr (by omega) hl,?_⟩
  have he := hM.trans_le (Nat.cast_le (α := ℝ) |>.mpr ht')
  have hp := lt_trans (by positivity : 0 < 18/ξ) he
  rw [div_le_iff₀ hp]
  linarith [(div_lt_iff₀ hx).mp he]

theorem seam_uniform (H C : ℕ) (hb : 0 < b) (hB : 0 < B) (hx : 0 < ξ) :
    ∀ᶠ u in atTop, ∀ R, shortEnd u < R → SeamScale H C b B R ξ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (seam_large H C hb hB hx)
  filter_upwards [eventually_ge_atTop (4*N)] with u hu
  intro R hr
  have hh : u ≤ u^40 := Nat.le_self_pow (by decide) _
  unfold shortEnd at hr
  exact hN _ (by omega)

theorem Selected.select_tag (s : Selected ht e p α ε H C u (Pieces.limit V) b w R)
    (hb : 0 < b) (hB : 0 < B) (h : SeamScale H C b B R ξ) :
    ∃ J : p.sizes, seamFloor b (cutRoot B R) < J.val ∧
      (seamFloor b (cutRoot B R):ℝ)*(joinCost p J)^2 ≤ cutRoot B R := by
  have hd := (nested_le (t := cutRoot B R) C hb).1
  exact choose_seam s.plan.sizes s.plan.power hb ((root_linear hB).trans s.bound)
    (h.start.trans hd) ((by norm_num : 2 ≤ 32).trans (h.size.trans hd))

end LinearCycles.Pieces
end
