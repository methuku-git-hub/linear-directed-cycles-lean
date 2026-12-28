module

public import LinearCycles.LocalTest

/-! The same local estimate survives rotation by a uniformly sampled automorphism fixing the starting vertex. For the last pieces only the case of a full-length probe can be affected. -/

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

variable (s : Selected ht e p α ε H C u L b w R) (h : Dimensions α ε C B R) (hb : 0 < B)

include s h hb

theorem Selected.future_left (j : Fin ((cutWindow B R).right+1)) (hg : g • e = e) :
    LocalEnd (model ht e p w) C B true (cutLaw ht e p R (cutWindow B R) w) (rotated g j) := by
  intro l hl F hF d hd h₁ h₂
  simp only [rotated,probe_turn]
  have he := (model ht e p w).kept_turn (preserved ht e p w g hg) l F
  exact (s.local_left h hb hl (F := fun x => F (turn (rotate g) x)) (fun x => hF _)
    hd (he.trans_le h₁) (he.trans_le h₂) j).trans (by linarith [probeCost_nn C B l hd])

theorem Selected.trim_left :
    LocalEnd (model ht e p w) C B true (endLaw ht e p R (cutWindow B R) w) readCut := by
  intro l hl F hF d hd h₁ h₂
  exact end_mean _ _ _ _ _ _ (probe true l F) (fun j _ hg => s.future_left h hb j hg hl hF hd h₁ h₂)

theorem Selected.trim_right :
    LocalEnd (model ht e p w) C B false (endLaw ht e p R (cutWindow B R) w) readCut := by
  intro l hl F hF d hd h₁ h₂
  let a := cutWindow B R
  let W := cutLaw ht e p R a w
  let Q := Tests.flat (Fin (a.right+1))
  let f := fun (g : Aut X) (j : Fin (a.right+1)) (z : CutWord X p R a) =>
    probe false l F (rotated g j z)
  unfold endLaw
  rw [tensor_mean]
  simp_rw [tensor_mean]
  change Q.mean (fun j => W.mean (fun z => (fixing ht e).mean (fun g => f g j z))) ≤ _
  have heq (j : Fin (a.right+1)) := exchange W (fixing ht e) (fun z g => f g j z)
  simp_rw [heq]
  rw [exchange Q (fixing ht e)]
  refine (Law.mono_support _ (g := fun _ => 2*probeCost C B l d) ?_).trans_eq (Law.mean_const _ _)
  intro g hg
  have he := (model ht e p w).kept_turn (preserved ht e p w g (fixed_at hg)) l F
  have ha := s.local_right h hb hl hF hd h₁ h₂
  have ha' := s.local_right h hb hl (F := fun x => F (turn (rotate g) x)) (fun x => hF _)
    hd (he.trans_le h₁) (he.trans_le h₂)
  rw [two_mul]
  refine le_trans ?_ (add_le_add ha ha')
  unfold cutMean
  rw [← Law.plus]
  apply Law.mono
  intro j
  rw [← Law.plus]
  exact Law.mono _ fun z => probe_turn_right _ hF _ _

end LinearCycles.Pieces
end
