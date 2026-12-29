module

public import LinearCycles.WholeRecords
public import LinearCycles.ItineraryProduct
public import LinearCycles.DiffuseWalk

/-! Fix the common parameters and the longest retained length. The short or long classification is made at the scale of that length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}

structure Selection (ht : VertexTransitive X) (e : V) (α ε : ℝ) (C B u : ℕ) where
  p : Plan
  H : ℕ
  L : ℕ
  b : ℕ
  w : Edge X → ℝ
  idx : Candidate V u
  trial : Trial ht e p α ε H C u L b
  scale : UniformScale α ε C B u
  exponent : 401*10000 ≤ B
  valid : w ∈ domain (Edge X)
  chosen : Chosen X len (lengthMass ht e p C u w) (mixture ht e p u B w) idx

namespace Selection
variable (s : Selection ht e α ε C B u)

def size := len s.idx
def kernel := actual ht e s.p C B s.w s.idx
abbrev Length := Subtype (Retain (lengthMass ht e s.p C u s.w) len)
abbrev Live (R : ℕ) := Selected ht e s.p α ε s.H C u s.L s.b s.w R

theorem live (i : s.Length) : s.Live (len i.val) :=
  s.trial.retained s.valid i.property

theorem length_le (i : s.Length) : len i.val ≤ s.size := s.chosen.last _ i.property

theorem longest : s.Live s.size := s.trial.retained s.valid s.chosen.selected

theorem dimensions (h : s.Live R) : Dimensions α ε C B R :=
  s.scale.dimensions R h.live.1

def long (R : ℕ) := (s.size:ℝ)^((1:ℝ)/1000) ≤ R

theorem long_last : s.long s.size := by
  have h : (1:ℝ) ≤ s.size := by exact_mod_cast s.longest.pos
  exact (rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (rpow_one _)

theorem omitted_small (hl : s.long R) :
    omitted R ≤ 1/(s.size:ℝ)^((1:ℝ)/100) := by
  have hp : 0 < (s.size:ℝ) := by exact_mod_cast s.longest.pos
  have h := pow_le_pow_left₀ (by positivity) hl 10
  rw [← rpow_mul_natCast hp.le,show (1:ℝ)/1000*↑(10:ℕ) = 1/100 by norm_num] at h
  exact one_div_le_one_div_of_le (by positivity) h

end Selection

end LinearCycles.Pieces
end
