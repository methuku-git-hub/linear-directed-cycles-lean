module

public import LinearCycles.ChosenWalk

/-! Without any middle-vertex assumption, obtain a smooth transition supported by short walks with exponentially small entries in the large-ball case. -/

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

theorem smooth_parameters (hc : 3 ≤ C) (hb : 101 ≤ B)
    (ha : 0 < α) (ha' : α ≤ 1/10^24) (he : 0 < ε) (he' : ε ≤ 1/10^24) :
    ∃ H U : ℕ, ∀ u ≥ U, UniformScale α ε C B u ∧
      ∀ b ≥ 20, ∀ n L, ∃ p, Calibrated p α ε H C u n L b := by
  obtain ⟨H,U,hu⟩ := parameters ha (by linarith) he (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scale_exists C hb ha ha' he')
  exact ⟨H,max U N,fun u h => ⟨hN u (by omega),hu u (by omega) C hc⟩⟩

theorem smooth_large_ball :
    ∃ N : ℕ, ∀ u ≥ N, ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      VertexTransitive X → exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) →
        ∃ R K, u^40 ≤ 4*R ∧ SmoothWalk X e R K := by
  obtain ⟨H,N,hN⟩ := smooth_parameters (by norm_num : 3 ≤ (10:ℕ)^6)
    (by norm_num : 101 ≤ (10:ℕ)^8) (by norm_num : (0:ℝ) < 1/10^100) (by norm_num)
    (by norm_num : (0:ℝ) < 1/10^100) (by norm_num)
  refine ⟨N,?_⟩
  intro u hu V _ X e ht h
  obtain ⟨g,hp⟩ := hN u hu
  obtain ⟨p,hc⟩ := hp (10^30) (by norm_num) (Fintype.card V) (Pieces.limit V)
  exact Trial.smooth_walk (ht := ht) ⟨hc,h⟩ g

theorem walk_alternative :
    ∃ N : ℕ, ∀ u ≥ N, ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (∃ c : Cycle X, δ * (Nat.card V : ℝ) ≤ c.length) ∨
        ∃ R K, u^40 ≤ 4*R ∧ (R:ℝ) ≤ (log (Nat.card V))^2 ∧ SmoothWalk X e R K := by
  obtain ⟨N,hN⟩ := smooth_large_ball
  obtain ⟨M,hM⟩ := large_forward
  refine ⟨max N M,?_⟩
  intro u hu
  obtain ⟨δ,hδ,h⟩ := hM u (by omega)
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hc ht
  rcases h V X e hn hc ht with hh|hh
  · exact Or.inl hh
  obtain ⟨R,K,hR,hK⟩ := hN u (by omega) V X e ht hh
  exact Or.inr ⟨R,K,hR,hK.log_order,hK⟩

end LinearCycles.Pieces
end
