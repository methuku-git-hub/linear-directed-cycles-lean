module

public import LinearCycles.RecordedNetwork
public import LinearCycles.DiffuseAlternative

/-! An unconditional reduction with the entire network. All precision parameters, including a lower threshold on the growing walk scale, are chosen before the order of the digraph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
open Filter
variable {b : ℕ} {ξ τ : ℝ}

theorem network_alternative (hC : 3 ≤ C) (hB : 401*10000 ≤ B) (hb : 20 ≤ b)
    (he : 21*localDegree C B ≤ b) (ha : 0 < α) (ha' : α ≤ 1/10^24)
    (hp : 0 < τ) (ht' : τ ≤ 1/10^6) (hx : 0 < ξ) (hx' : ξ ≤ 1/10^64) (hτ : 3*ξ ≤ τ^4) :
    ∃ ε : ℝ, ∃ U : ℕ, ∀ u ≥ U, ∀ γ₀ : ℝ, 0 < γ₀ → ∀ M : ℕ,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
        2 ≤ Nat.card V → Connected X → ∀ ht : VertexTransitive X,
        (∃ c : Cycle X, δ * (Nat.card V:ℝ) ≤ c.length) ∨
          ∃ s : Selection ht e α ε C B u, M < s.size ∧
            (∀ a v, s.kernel a v ≤ exp (-(linearRate α C * s.size))) ∧
            Nonempty (s.Network (walkExponent b C B) γ₀ τ ξ) := by
  have hB₀ : 0 < B := by omega
  have hb₀ : 0 < b := by omega
  have hg := walkExponent_pos C hb₀ hB₀
  obtain ⟨ε,H,N,hc,hN⟩ := diffuse_parameters hC (by omega : 101 ≤ B) hb ha ha' hx
  obtain ⟨J,hJ⟩ := unbounded_scales hg
  refine ⟨ε,max J N,?_⟩
  intro u hu γ₀ h₀ M
  obtain ⟨P,hP⟩ := eventually_atTop.mp (sampling_scale hg h₀ hp hx)
  obtain ⟨δ,hδ,h⟩ := hJ u (by omega) (max M P)
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hconn ht
  rcases h V X e hn hconn ht with hh|⟨hball,hs⟩
  · exact Or.inl hh
  obtain ⟨sc,hv,ss,hs'⟩ := hN u (by omega)
  obtain ⟨p,hp'⟩ := hs' (Fintype.card V) (Pieces.limit V)
  have h₁ := early_estimates ht e p H (Pieces.limit V) sc hB₀ he hv hc
  have tr : Trial ht e p α ε H C u (Pieces.limit V) b := ⟨hp',hball⟩
  obtain ⟨w,hw,idx,hch⟩ := tr.choose sc
  let s : Selection ht e α ε C B u :=
    ⟨p,H,Pieces.limit V,b,w,idx,tr,sc,hB,hw,hch⟩
  have hf : WalkScale X e s.size s.kernel (walkExponent b C B) ξ :=
    tr.chosen_diffuse sc hB₀ hb₀ (h₁.lists hB₀ hb₀ sc ss) hw hch
  have hl := hs _ _ ξ s.longest.scale.1 hx.le hx' hf
  exact Or.inr ⟨s,lt_of_le_of_lt (le_max_left _ _) hl,tr.linear_atom sc hw hch,
    s.network_exists hf (hP s.size ((le_max_right _ _).trans hl.le)) hp ht' hτ⟩

end LinearCycles.Pieces
end
