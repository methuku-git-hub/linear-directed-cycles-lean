module

public import LinearCycles.CrossProbe
public import LinearCycles.LocalFresh

/-! Average over the three portions of a crossing. Exchange the order of the independent samples so the long portion can be tested last. -/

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

theorem Selected.first_long (s : Selected ht e p α ε H C u L b w R)
    (hn : p.cutoff ≤ n) (hl : n ≤ 3*l₁) (hl' : l₁ < R) (side : Bool)
    (l₂ l₃ B : ℕ) (r y : List (Letters X p)) :
    (model ht e p w).keptAvg l₁ (fun x => twoPieces ht e p w n side l₂ l₃ x r y) ≤
      crossCost p α C B n := by
  let D := model ht e p w
  have hv := s.close_bound hn hl hl' [] (portion side l₂ r ++ portion true l₃ y)
  simp only [List.nil_append,← List.append_assoc] at hv
  refine le_trans (D.kept_mono ?_) (hv.trans ?_)
  · intro x _
    unfold twoPieces
    split
    · exact le_rfl
    exact (close_unit _ _ _ _ _ _).1
  have hh := (slot_rate p C B n s.plan.bounds.alpha.le).1
  have hh' := probeCost_ge C B n (slot_nn p (crossAlpha α C B) n)
  unfold crossCost
  linarith [slot_nn p α n]

theorem Selected.triple_cost (s : Selected ht e p α ε H C u L b w R)
    (hm : LocalEnd (model ht e p w) C B side P G)
    (hy : LocalEnd (model ht e p w) C B true Q G')
    (hn : p.cutoff ≤ n) (hs : l₁+l₂+l₃ = n)
    (h₁ : l₁ < R) (h₂ : l₂ < R) (h₃ : l₃ < R) :
    Q.mean (fun y => P.mean fun r => (model ht e p w).keptAvg l₁
      (fun x => twoPieces ht e p w n side l₂ l₃ x (G r) (G' y))) ≤ crossCost p α C B n := by
  let D := model ht e p w
  let c := crossCost p α C B n
  by_cases ha : n ≤ 3*l₁
  · refine (Q.mono (g := fun _ => c) ?_).trans_eq (Q.mean_const _)
    intro y
    exact (P.mono (g := fun _ => c) (fun r => s.first_long hn ha h₁ side l₂ l₃ B (G r) (G' y))).trans_eq
      (P.mean_const _)
  by_cases hb : n ≤ 3*l₂
  · refine (Q.mono (g := fun _ => c) ?_).trans_eq (Q.mean_const _)
    intro y
    rw [mean_kept]
    apply D.kept_le (s.advance.1 _ h₁).1
    intro x _
    exact le_trans (P.mono fun r => two_middle ht e p w n side l₂ l₃ x (G r) (G' y))
      (hm.close s hn hb h₂ (by omega) _ _)
  rw [exchange]
  refine (P.mono (g := fun _ => c) ?_).trans_eq (P.mean_const _)
  intro r
  rw [mean_kept]
  apply D.kept_le (s.advance.1 _ h₁).1
  intro x _
  exact le_trans (Q.mono fun y => two_final ht e p w n side l₂ l₃ x (G r) (G' y))
    (hy.close s hn (by omega : n ≤ 3*l₃) h₃ (by omega) _ _)

end LinearCycles.Pieces
end
