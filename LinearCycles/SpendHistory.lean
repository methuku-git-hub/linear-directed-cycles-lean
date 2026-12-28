module

public import LinearCycles.CutSpend

/-! Separate the prefix by exchanging independent retained averages. Its frame may act on the list, but no factor for the number of possible frames appears. -/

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
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}

def triple (D : Model (Letters X p) V) (l m k : ℕ) (A : Charge X p) (i : ℕ) :=
  D.keptAvg l (fun x => D.keptAvg m fun r => D.keptAvg k fun y => A i x r y)

theorem move_pair (D : Model (Letters X p) V) (m k l : ℕ)
    (F : List (Letters X p) → List (Letters X p) → List (Letters X p) → ℝ) :
    D.keptAvg m (fun r => D.keptAvg k fun y => D.keptAvg l fun x => F x r y) =
      D.keptAvg l (fun x => D.keptAvg m fun r => D.keptAvg k fun y => F x r y) := by
  rw [exchange_kept D l m (fun x r => D.keptAvg k (F x r))]
  exact D.kept_congr fun r _ => exchange_kept D k l (fun y x => F x r y)

theorem paid_nn (ht : VertexTransitive X) (e : V) (D : Model (Letters X p) V)
    (n t : ℕ) (g : Aut X) (hB : ∀ h i x r y, 0 ≤ B₀ h i x r y)
    (i m : ℕ) (r y : List (Letters X p)) :
    0 ≤ paidMean ht e D n t g B₀ i m r y := by
  unfold paidMean
  split
  · exact D.kept_nn _ fun _ => D.kept_nn _ fun _ => hB _ _ _ _ _
  exact le_rfl

theorem spend_history (ht : VertexTransitive X) (e : V) (g : Aut X)
    (hb : D.Before ε S) (hn : n < S) (hc : 0 ≤ c)
    (hh : t^2 ≤ i → m ≤ t → ∀ h, triple D (i+1-m) m k (B₀ h) i ≤ c) :
    D.keptAvg m (fun r => D.keptAvg k (fun y => paidMean ht e D n t g B₀ i m r y)) ≤ c := by
  by_cases hi : t^2 ≤ i ∧ m ≤ t
  · simp only [paidMean,ite_eq_left hi]
    rw [move_pair D m k (n-(i+1-m)) (fun z r y => D.keptAvg (i+1-m)
      fun x => B₀ (g * frame ht e z) i x r y)]
    apply D.kept_le (hb _ (by omega)).1
    intro z _
    rw [move_pair D m k (i+1-m) (fun x r y => B₀ (g * frame ht e z) i x r y)]
    exact hh hi.1 hi.2 _
  simp only [paidMean,ite_eq_right hi,D.kept_zero]
  exact hc

end LinearCycles.Pieces
end
