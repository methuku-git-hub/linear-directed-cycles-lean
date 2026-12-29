module

public import LinearCycles.TurnLocality
public import LinearCycles.PointFamily

/-! All candidate charges at a fixed site can be read near that site on the support. Each overload lies on an arc with both endpoints in the indicated ball. -/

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
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (hr : ReserveScale s.size)
  (c : s.Costs)
open Allocation
variable {n : ℕ} {x : Draw X s.turn.Ω} {A : Finset (Arc V)}
variable (hs : ProductScale s.size D₂ n)
variable (ha : ArcBudget s.size) (htau : τ ≤ 1/10^40)
variable {q : Turn V} {j : Arc V} {z : s.turn.Ω}
  (hx : (Law.independent G.law).mass x ≠ 0)
open Law
variable {y : Draw X s.turn.Ω} (hy : (independent G.law).mass y ≠ 0)

include hx in
theorem fees_local (hf : G.fees (turnCosts a h) q v x ≠ 0) :
    coordinates q ⊆ region X (s.size^4) location {v} := by
  have hh (b : Arc V) (hb : b ∈ ends q) :
      Region.Near X (50*s.size^4) {v} b.1 :=
    ⟨v,mem_singleton_self _,(reverse_underlying (G.fees_near a h hx hf hb)).mono (by omega)⟩
  have h₁ := hh q.1 ((ends_pair _ _).mpr (.inl rfl))
  have h₂ := hh q.2 ((ends_pair _ _).mpr (.inr rfl))
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [coordinates,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  exact h₁

include hx hy in
theorem fees_agree (he : Agree (region X (s.size^4) location {v}) x y) (q : Turn V) :
    G.fees (turnCosts a h) q v x = G.fees (turnCosts a h) q v y := by
  by_cases hu : coordinates q ⊆ region X (s.size^4) location {v}
  · exact G.fees_dep (turnCosts a h) q v x y (fun i hi => he i (hu hi))
  exact (not_ne_iff.mp (mt (G.fees_local a h hx) hu)).trans
    (not_ne_iff.mp (mt (G.fees_local a h hy) hu)).symm

theorem overload_reads (j : Arc V) (v : V) :
    ReadsOn G.law (region X (s.size^4) location {v}) (G.overloaded (turnCosts a h) j v) := by
  intro x y hx hy he
  unfold overloaded
  rw [sum_congr rfl (fun q _ => G.fees_agree a h hx hy he q)]

def nearby (s : Selection ht e α ε C B u) (v : V) :=
  around X (100*s.size^4) v ×ˢ around X (100*s.size^4) v

include hx in
theorem overload_near (ho : G.overloaded (turnCosts a h) j v x) : j ∈ nearby s v := by
  have hp : 0 < 10*watchCut s.size := by
    have := zero_lt_one.trans_le G.scales.one
    unfold watchCut; positivity
  obtain ⟨q,hq,hf⟩ := exists_ne_zero_of_sum_ne_zero (hp.trans_le ho).ne'
  have hj := (mem_filter.mp hq).2
  have hu := reverse_underlying (G.fees_near a h hx hf hj)
  refine mem_product.mpr ⟨mem_around.mpr (hu.mono (by omega)),mem_around.mpr ?_⟩
  change G.fees (turnCosts a h) q v x ≠ 0 at hf
  unfold fees Sampling.thin at hf
  split at hf <;> [contradiction; skip]
  obtain ⟨z,hz,_⟩ := load_witness (div_ne_zero_iff.mp hf).1
  obtain ⟨_,hf,hg⟩ := active_pair hz
  refine (hu.trans (short_arc s.turn.paths G.frame G.rates hx (b := j) ?_)).mono (by omega)
  rcases (ends_pair _ _).mp hj with rfl|rfl
  · exact hf
  exact hg

end Network
end Selection

end LinearCycles.Pieces
end
