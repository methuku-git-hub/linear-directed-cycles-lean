module

public import LinearCycles.FrameDegree
public import LinearCycles.ListFamily

/-! A sampled arc with positive probability has both endpoints close to its chosen join. The degree tests can therefore read only arcs with tails near their centers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable {r : ℕ} {D τ m : ℝ} {T₀ : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {x y : Draw X A}
variable (h : Frame X r K D τ m T₀ E Z) (a₀ : Rates p (joint T₀ Z o))
variable (j : V → Arc V) (hj : Function.Injective j)

theorem arc_support (hx : (independent (sample P a)).mass x ≠ 0) (b : Arc V) :
    (arcLaw X a b).mass (choices x b) ≠ 0 :=
  fun h => hx (prod_eq_zero (mem_univ (Sum.inl b : Coordinate V))
    (show (sample P a (.inl b)).mass (x (.inl b)) = 0 from h))

theorem joint_support (hx : (independent (sample P a)).mass x ≠ 0) {b : Arc V}
    (hc : choices x b ≠ none) : J b (endpoint b (choices x b)) ≠ 0 := by
  have hp := arc_support P a hx b
  rcases hz : choices x b with _|⟨d,u,g⟩
  · exact (hc hz).elim
  rw [hz] at hp
  intro he
  change J b u = 0 at he
  exact hp (by simp [arcLaw,he])

include h
theorem join_distance (hx : (independent (sample P a₀)).mass x ≠ 0) {b : Arc V}
    (hc : choices x b ≠ none) :
    ReachWithin (undirected X) (3*r) b.1 (endpoint b (choices x b)) ∧
    ReachWithin (undirected X) (3*r) (endpoint b (choices x b)) b.2 := by
  have hh := joint_support P a₀ hx hc
  exact ⟨h.joint_loc hh,h.span.Q.under _ _ (h.joint_bound hh).2.2⟩

theorem short_arc (hx : (independent (sample P a₀)).mass x ≠ 0) {b : Arc V}
    (hc : choices x b ≠ none) : ReachWithin (undirected X) (6*r) b.1 b.2 := by
  obtain ⟨h₁,h₂⟩ := join_distance P h a₀ hx hc
  exact (h₁.trans h₂).mono (by omega)

theorem row_agree (hx : (independent (sample P a₀)).mass x ≠ 0)
    (hy : (independent (sample P a₀)).mass y ≠ 0)
    (he : Agree (region X r location {v}) x y) (k : V) :
    taken x (v,k) = taken y (v,k) ∧ taken x (k,v) = taken y (k,v) := by
  have h₁ : choices x (v,k) = choices y (v,k) :=
    he (.inl (v,k)) (mem_filter.mpr ⟨mem_univ _,Region.Near.of_mem (mem_singleton_self _)⟩)
  have h₂ : choices x (k,v) = choices y (k,v) := by
    by_cases ht : ReachWithin (undirected X) (6*r) k v
    · exact he (.inl (k,v)) (mem_filter.mpr ⟨mem_univ _,v,mem_singleton_self _,
        (reverse_underlying ht).mono (by omega)⟩)
    have ha : choices x (k,v) = none := Classical.byContradiction fun hn => ht (short_arc P h a₀ hx hn)
    have hb : choices y (k,v) = none := Classical.byContradiction fun hn => ht (short_arc P h a₀ hy hn)
    exact ha.trans hb.symm
  simp only [taken,h₁,h₂,and_self]

end LinearCycles.Sampling
end
