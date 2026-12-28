module

public import LinearCycles.WindowGrowth

/-! Uniform smoothing at every sufficiently large terminal length for all admissible graphs, weights and stopping laws. -/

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
open Tests
variable {f : ℕ → Observation V → ℝ}
variable {B : ℕ}

def cutWindow (B R : ℕ) := powers (cutRoot B R)
def tailLength (B R : ℕ) := (cutRoot B R)^100 + 1

structure Dimensions (α ε : ℝ) (C B R : ℕ) : Prop where
  large : (10^24)^10 ≤ cutRoot B R
  short : (cutWindow B R).short R
  log_small : log (ratioLimit R C) ≤ (cutRoot B R:ℝ)/10^24
  smooth : SmoothWindow (cutWindow B R) α ε C R (cutRoot B R)

theorem Dimensions.tail (h : Dimensions α ε C B R) : tailLength B R < R := by
  have hh := h.short
  unfold Window.short at hh
  change (cutWindow B R).left + 1 < R
  omega

theorem dimensions_large (C : ℕ) (hb : 101 ≤ B) (ha : α ≤ 1/10^24)
    (he : ε ≤ 1/10^24) : ∀ᶠ R in atTop, Dimensions α ε C B R := by
  have hp : 0 < B := by omega
  filter_upwards [eventually_ge_atTop 1,root_large hp ((10^24)^10),
    root_large hp ((4*10^24*(C+12)*B)^2)] with R hr ht hu
  have hn := show 10 ≤ cutRoot B R from le_trans (by norm_num) ht
  have hs := powers_short hn hb (root_le hp)
  have hl := small_log hp hr rfl hu (C := C)
  have hh : (10^24:ℝ)^10 ≤ cutRoot B R := by exact_mod_cast ht
  have hv : (10:ℝ)^24 ≤ cutRoot B R := by linarith
  have h₁ : 1 ≤ (cutRoot B R:ℝ) := by linarith
  refine ⟨ht,hs,hl,Window.fits_short hs,by omega,le_self_pow₀ (by omega) (by decide),
    tiny_cost hr hh hl ha he,?_,power_mass hv hl,power_shift hv hl⟩
  rw [cutWindow,depth_eq h₁]
  exact le_self_pow₀ h₁ (by decide)

theorem uniform_smoothing (C : ℕ) (hb : 101 ≤ B) (ha : α ≤ 1/10^24) (he : ε ≤ 1/10^24) :
    ∃ N, ∀ R ≥ N, ∀ {V : Type} [Fintype V] {X : Digraph V} {ht : VertexTransitive X} {e : V}
      {p : Plan} {H u L b : ℕ} {w : Edge X → ℝ},
      Selected ht e p α ε H C u L b w R →
      ∀ j, average X w (cutAt ht e p R (cutWindow B R) w j) ≤ 1/10^6 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (dimensions_large C hb ha he)
  refine ⟨N,?_⟩
  intro R hr V _ X ht e p H u L b w s j
  exact s.smooth (hN R hr).smooth j

end LinearCycles.Pieces
end
