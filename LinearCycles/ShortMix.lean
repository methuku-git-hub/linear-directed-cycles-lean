module

public import LinearCycles.WordGuess
public import LinearCycles.NestedRoot

/-! Uniformly dominate the intervening law by a sum of retained laws at lengths no greater than the short window. -/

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
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}
variable {K₁ K₂ : Kernel V} {q₀ : ℕ} {o v₀ y₀ : V}
variable {J : p.sizes} {z' : List (Letters X p)}
variable {z₀ : ℕ}

def ShortMix (D : Model (Letters X p) V) (b C t : ℕ) (P : Law T) (G : T → List (Letters X p)) :=
  (∀ r, (G r).length ≤ shortWindow b C t) ∧
    ∃ (I : Finset ℕ) (v : ℕ → ℝ), D.Envelope P G I v ∧
      (∀ m ∈ I, 0 ≤ v m) ∧ (∀ m ∈ I, m ≤ shortWindow b C t) ∧
      ∑ m ∈ I, v m ≤ (seamFloor b t:ℝ)

theorem short_empty (D : Model (Letters X p) V) (hd : 1 ≤ seamFloor b t) :
    ShortMix D b C t (Law.point ()) (fun _ => []) := by
  refine ⟨fun _ => Nat.zero_le _,{0},fun _ => 1,D.empty_envelope _,fun _ _ => zero_le_one,?_,?_⟩
  · intro m hm
    rw [mem_singleton.mp hm]
    exact Nat.zero_le _
  rw [sum_singleton]
  exact_mod_cast hd

theorem Selected.short_mix (s : Selected ht e p α ε H C u L b w R)
    (hs : a.short R) (hz : 8 ≤ shortWindow b C t) (hm : R ≤ shortWindow b C t) :
    ShortMix (model ht e p w) b C t (endLaw ht e p R a w) readCut := by
  refine ⟨?_,Finset.range R,fun _ => 8*(R:ℝ)^(C+1),s.end_envelope hs,
    fun _ _ => by positivity,fun m h => (mem_range.mp h).le.trans hm,short_price hz hm⟩
  intro z
  rw [read_length]
  omega

theorem tail_mono (hb : 0 < B) (hr : R ≤ S) : tailLength B R ≤ tailLength B S :=
  Nat.add_le_add_right (Nat.pow_le_pow_left (le_root hb ((root_le hb).trans hr)) _) _

end LinearCycles.Pieces
end
