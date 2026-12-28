module

public import LinearCycles.GeometryBill
public import LinearCycles.GapWitness
public import LinearCycles.SpacingBill
public import LinearCycles.EarlyKernel

/-! The two early losses together. Both estimates are uniform for the empty walk and for the extra trimmed walk inserted between two joins. -/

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
variable {j₁ : Fin ((cutWindow B R).right+1)}
open Geometry
variable {Y₀ : List (Letters X p) → V} {S₀ : List (Letters X p) → Finset V}
variable {i₀ : Pair p.radius}
variable {A : Type} [Fintype A] {Q : Law A} {G' : A → List (Letters X p)}
variable {l₁ l₂ l₃ : ℕ}
variable {v₁ : Bool × ℕ × ℕ × ℕ}

def earlyCost (α ε : ℝ) (C B : ℕ) :=
  4*(localFactor C B*ε) + tailFactor C B (crossHalf α C B)*(ε/12)

theorem Selected.early_bill (s : Selected ht e p α ε H C u L b w R)
    (h : Dimensions α ε C B R) (hB : 0 < B) (hb : 21*localDegree C B ≤ b)
    (hv : Wide (crossHalf α C B) ε u) (hc : earlyCost α ε C B ≤ ξ/4)
    (hm : ∀ side, LocalEnd (model ht e p w) C B side P G)
    (hl : ∀ z, (G z).length < R) (J : p.sizes) :
    EarlyBound ht e p w J R (cutRoot B R) P G (ξ/4) := by
  intro j g hg
  let D := model ht e p w
  change Fin ((cutWindow B R).right+1) at j
  change bill ht e p w R (cutWindow B R) j g P G (freeMean D (earlyLoss ht e p w J)) ≤ ξ/4
  have hs := s.spacing_bill h hB hb (hm true) (hm false) j hg
  have ht₁ := (s.geometry_bill h hB hm j hg).trans (s.geometry_small hv)
  refine le_trans ?_ ((add_le_add hs ht₁).trans hc)
  rw [← bill_add]
  unfold bill
  refine Law.mono _ fun z => P.mono fun t => ?_
  simp only [← free_add]
  unfold freeMean
  split
  · have hy : (rotated g j z).length < R := by
      rw [rotated,turn_length,cut_length]
      have := s.pos
      omega
    have hi : z.1.val+1 < R := by
      have ha := h.short
      unfold Window.short at ha
      have := z.1.isLt
      omega
    exact D.kept_mono fun x hx => s.early_charge (by omega) (hl t) hy J _
  exact le_rfl

theorem early_estimates (ht : VertexTransitive X) (e : V) (p : Plan) (H L : ℕ)
    (sc : UniformScale α ε C B u) (hB : 0 < B) (hb : 21*localDegree C B ≤ b)
    (hv : Wide (crossHalf α C B) ε u) (hc : earlyCost α ε C B ≤ ξ/4) :
    EarlyEstimates ht e p α ε H C u L b B ξ := by
  intro w R s t J _
  have hd := sc.dimensions R s.live.1
  constructor
  · exact s.early_bill hd hB hb hv hc (local_empty _ _ _) (fun _ => s.pos) J
  intro m sm hm
  have hm' := sc.dimensions m sm.live.1
  have hb' : 0 < b := by unfold localDegree at hb; omega
  have hr := hm.trans ((nested_le C hb').1.trans ((nested_le C hb').2.trans (root_linear hB)))
  refine s.early_bill hd hB hb hv hc ?_ ?_ J
  · intro side
    cases side
    · exact sm.trim_right hm' hB
    exact sm.trim_left hm' hB
  intro z
  rw [read_length]
  have := sm.pos
  omega

end LinearCycles.Pieces
end
