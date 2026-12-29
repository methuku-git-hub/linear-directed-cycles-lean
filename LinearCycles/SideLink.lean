module

public import LinearCycles.CorePosition
public import LinearCycles.PlainSegment

/-! Realize any initial or terminal sublist at a single level. The index interval of the sublist is computed in the complete turn. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}
open Sampling.Returns Cuts Extraction
variable {p}
namespace Packing
variable (w : p.Packing) {l : s.Index (p.record i)}
variable {x y : V} {U W Y : List s.Constituent} {A : Levels V} {k : ℕ}

theorem plain_part {z : s.Constituent} (hn : z.core = none)
    (hz : z ∈ s.turn.parts (p.record i)) (hr : segment z x y) {P : ℕ → Prop}
    (hh : ∀ v, (w.labels he).Visit w.threshold i P v (s.census v z).seen → A v k) :
    Reachable (A.edge X) x y := by
  exact (plain_link hn hr (fun v hv => hh v (w.fixed_visit he (paid_fixed hz hv)
    ((s.cutoff_unit _).trans (plain_payment hn hv))))).2

theorem side_link (hU : s.turn.parts (p.record i) = U ++ W ++ Y) (hr : Run segment W x y)
    (hh : ∀ v, (w.labels he).Visit w.threshold i
      (fun l => preceding U ≤ l ∧ l < preceding U + preceding W) v
      (count (s.census v) W).seen → A v k) :
    Reachable (A.edge X) x y := by
  refine run_reach hr ?_
  rintro a z c rfl x' y' hz
  have hz' : z ∈ s.turn.parts (p.record i) := by rw [hU]; simp
  have hu (v : V) (hv : (w.labels he).Visit w.threshold i
      (fun l => preceding U ≤ l ∧ l < preceding U + preceding (a ++ z::c)) v
      (s.census v z).seen) : A v k :=
    hh v (hv.mono (fun _ h => h) (count_at _ _ _ _))
  cases z with
  | short | tail => exact w.plain_part he rfl hz' hz hu
  | exterior b j =>
    have hf : s.turn.parts (p.record i) = (U ++ a) ++ .exterior b j :: (c ++ Y) := by
      rw [hU]
      simp only [List.append_assoc,List.cons_append]
    obtain ⟨l,hl,rfl⟩ := part_index hf
    obtain ⟨rfl,rfl⟩ := hz
    have hl' : preceding U ≤ l.val ∧
        l.val < preceding U + preceding (a ++ .exterior (p.family i l) j :: c) := by
      simp only [hl,preceding_append,preceding_cons]
      omega
    refine (Levels.link.relabel ((p.family i l).retained_link j (w.supported i l)) (fun _ => k) ?_).2
    rintro v n ⟨a',ha,ha',rfl,_⟩
    exact hu _ ((w.part_visit he a' (le_trans (Nat.succ_pos _) ha) (ha'.trans_le (Nat.sub_le _ _))
      j hz').mono (by rintro m rfl; exact hl') le_rfl)

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
