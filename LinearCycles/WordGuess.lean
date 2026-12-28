module

public import LinearCycles.ListSample

/-! Reduction of the two kernel list tests to one word inequality at each fixed final cut and rotation. -/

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
open Tests
variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}

def Middle (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n R : ℕ) (a : Window) (P : Law T) (G : T → List (Letters X p)) (d ξ : ℝ) :=
  ∀ (j : Fin (a.right+1)) (g h : Aut X), g • e = e →
    ∀ U : V → Finset V, (∀ b, ((U b).card:ℝ) ≤ d) →
    (cutLaw ht e p R a w).mean (fun z => P.mean (fun r =>
      (model ht e p w).keptAvg n (fun x => hitList ht e h U x (G r ++ rotated g j z)))) ≤ ξ

theorem end_mean (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (f : List (Letters X p) → ℝ)
    (hh : ∀ (j : Fin (a.right+1)) (g : Aut X), g • e = e →
      (cutLaw ht e p R a w).mean (fun z => f (rotated g j z)) ≤ ξ) :
    (endLaw ht e p R a w).mean (fun z => f (readCut z)) ≤ ξ := by
  unfold endLaw
  rw [tensor_mean]
  refine le_trans (Law.mono _ (g := fun _ => ξ) ?_) (Law.mean_const _ _).le
  intro j
  rw [tensor_mean,exchange]
  exact (Law.mono_support _ (g := fun _ => ξ) (fun g hg => hh j g (fixed_at hg))).trans_eq
    (Law.mean_const _ _)

theorem Middle.guess (h : Middle ht e p w n R a P G d ξ) (hs : a.fits R)
    (hw : Samples ht e p P G K) :
    Guess (tailKernel ht e p w n) (conv K (trimmed ht e p R a w)) d ξ := by
  apply (hw.append (sample_trimmed ht e p w hs)).guess
  intro u U hu
  rw [tensor_mean,exchange]
  exact end_mean ht e p R a w (fun y => P.mean fun r =>
    (model ht e p w).keptAvg n (fun x => hitList ht e u U x (G r ++ y)))
      (fun j g hg => h j g u hg U hu)

theorem Middle.alone (h : Middle ht e p w n R a (Law.point ()) (fun _ => []) d ξ) (hs : a.fits R) :
    Guess (tailKernel ht e p w n) (trimmed ht e p R a w) d ξ := by
  apply (sample_trimmed ht e p w hs).guess
  intro u U hu
  apply end_mean ht e p R a w (fun y =>
    (model ht e p w).keptAvg n (fun x => hitList ht e u U x y))
  intro j g hg
  simpa only [Law.mean_const,List.nil_append] using h j g u hg U hu

theorem Selected.end_envelope (s : Selected ht e p α ε H C u L b w R) (hs : a.short R) :
    (model ht e p w).Envelope (endLaw ht e p R a w) readCut
      (Finset.range R) (fun _ => 8*(R:ℝ)^(C+1)) :=
  fun f hf => end_mean ht e p R a w f fun j g hg =>
    (s.cut_envelope hs j).turn (preserved ht e p w g hg) f hf

omit [Fintype V] in
theorem read_length (z : Fin (a.right+1) × CutWord X p R a × Aut X) :
    (readCut z).length = R-z.1.val-(z.2.1.1.val+1) := by
  unfold readCut rotated cutWord
  rw [turn_length,part_length _ _ (by rw [List.length_ofFn]; omega)]

end LinearCycles.Pieces
end
