module

public import LinearCycles.EarlyEstimates

/-! Conditional reduction from the two early-screen estimates to a common diffuse kernel. The exponent is independent of the tolerance, the graph and the scale. -/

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

theorem EarlyEstimates.lists
    (h : EarlyEstimates ht e p α ε H C u (Pieces.limit V) b B ξ)
    (hB : 0 < B) (hb : 0 < b)
    (sc : UniformScale α ε C B u)
    (ss : ∀ R, shortEnd u < R → SeamScale H C b B R ξ) :
    SpliceLists ht e p α ε H C u (Pieces.limit V) b B
      (spliceExponent b C B) (spliceExponent b C B) ξ := by
  intro w S R s' s hr
  have ds := ss R s.live.1
  have hs := Window.fits_short (sc.dimensions R s.live.1).short
  obtain ⟨J,hJ,hj⟩ := s.select_tag hb hB ds
  obtain ⟨h₁,h₂⟩ := h w R s J hJ
  have hz : 8 ≤ shortWindow b C (cutRoot B R) := le_trans (by norm_num) ds.size
  constructor
  · have hd : 1 ≤ seamFloor b (cutRoot B R) :=
      le_trans (by norm_num : 1 ≤ 8) (hz.trans (nested_le C hb).1)
    exact (s.middle_small s' hr hB hb ds sc hJ hj (short_empty _ hd) h₁).alone hs
  intro m sm hm
  have hm' : m ≤ shortWindow b C (cutRoot B R) := by
    exact_mod_cast hm.trans (nested_power hb hB rfl (le_trans (by norm_num : 2 ≤ 8) hz))
  have hd := (sc.dimensions m sm.live.1).short
  exact (s.middle_small s' hr hB hb ds sc hJ hj (sm.short_mix hd hz hm') (h₂ m sm hm')).guess hs
    (sample_trimmed ht e p w (Window.fits_short hd))

def walkExponent (b C B : ℕ) := min (spliceExponent b C B * spliceExponent b C B) (1/2)

theorem walkExponent_pos (C : ℕ) (hb : 0 < b) (hB : 0 < B) : 0 < walkExponent b C B := by
  have hh := (exponent_bounds C hb hB).1
  exact lt_min (mul_pos hh hh) (by norm_num)

theorem Trial.with_early (h : Trial ht e p α ε H C u (Pieces.limit V) b)
    (hB : 0 < B) (hb : 0 < b)
    (sc : UniformScale α ε C B u)
    (ss : ∀ R, shortEnd u < R → SeamScale H C b B R ξ)
    (he : EarlyEstimates ht e p α ε H C u (Pieces.limit V) b B ξ) :
    ∃ R K, u^40 ≤ 4*R ∧ R ≤ Pieces.limit V ∧ WalkScale X e R K (walkExponent b C B) ξ :=
  h.with_lists sc (he.lists hB hb sc ss) (exponent_bounds C hb hB).2
    (exponent_bounds C hb hB).1.le (min_le_left _ _) (min_le_right _ _)

end LinearCycles.Pieces
end
