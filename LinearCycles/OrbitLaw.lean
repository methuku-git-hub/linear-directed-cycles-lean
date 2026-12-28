module

public import LinearCycles.CommonPoint
public import LinearCycles.Marginals
public import DirectedCycles.ArcOrbits

/-! A probability vector on arcs induces an invariant choice of
outgoing neighbor. Coordinates in the same orbit can be repeated. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

abbrev Edge (X : Digraph V) := {a : V × V // X a.1 a.2}

variable {e : Edge X} {q : Edge X → ℝ}

def orbit (e : Edge X) := ArcOrbit (G := automorphismGroup X) e.val.1 e.val.2

def distribute (e : Edge X) (a b : V) : ℝ :=
  if orbit e a b then ((univ.filter (orbit e e.val.1)).card : ℝ)⁻¹ else 0

omit [Fintype V] in
theorem orbit_inv (e : Edge X) (g : Automorphism X) (a b : V) :
    orbit e (g.toEquiv a) (g.toEquiv b) ↔ orbit e a b :=
  arcOrbit_invariant _ _ (⟨g.toEquiv,g.map_arc⟩ : automorphismGroup X) a b

theorem distribute_sym (e : Edge X) : Sym X (distribute e) := by
  intro g a b
  simp [distribute,orbit_inv]

theorem distribute_stochastic (ht : VertexTransitive X) (e : Edge X) :
    Stochastic X (distribute e) := by
  have hi := distribute_sym e
  have hn : (univ.filter (orbit e e.val.1)).Nonempty :=
    ⟨e.val.2,mem_filter.mpr ⟨mem_univ _,arcOrbit_self _ _⟩⟩
  have hr : row (distribute e) e.val.1 = 1 := by
    have he := (Nat.cast_pos.mpr (card_pos.mpr hn) : (0:ℝ) < _)
    rw [row]
    simp only [distribute,← sum_filter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ he.ne']
  exact ⟨fun _ _ => by unfold distribute; split <;> positivity,
    fun a => (hi.rows ht a _).trans hr,fun b => (hi.balance ht _ b).symm.trans hr,hi⟩

def follow (X : Digraph V) (q : Edge X → ℝ) : Kernel V :=
  fun a b => ∑ e, q e * distribute e a b

def lazyStep (X : Digraph V) (q : Edge X → ℝ) := mix stay (follow X q)

theorem follow_stochastic (ht : VertexTransitive X) (hq : q ∈ domain (Edge X)) :
    Stochastic X (follow X q) := by
  refine ⟨fun a b => sum_nonneg fun e _ => mul_nonneg (hq.1 e)
    ((distribute_stochastic ht e).nonneg _ _),?_,?_,?_⟩
  · intro a
    unfold follow
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,(distribute_stochastic ht _).row,mul_one]
    exact hq.2
  · intro b
    unfold follow
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,(distribute_stochastic ht _).col,mul_one]
    exact hq.2
  intro g a b
  exact sum_congr rfl fun e _ => congrArg (q e * ·) (distribute_sym e g a b)

theorem lazy_stochastic (ht : VertexTransitive X) (hq : q ∈ domain (Edge X)) :
    Stochastic X (lazyStep X q) :=
  mix_stochastic stay_stochastic (follow_stochastic ht hq)

theorem lazy_arc (q : Edge X → ℝ) (a b : V) (h : lazyStep X q a b ≠ 0) :
    a = b ∨ X a b := by
  by_cases he : a = b
  · exact Or.inl he
  right
  by_contra hx
  have hn (e : Edge X) : ¬orbit e a b :=
    fun h => hx (arcOrbit_subset X (automorphismGroup_invariant X) e.property _ _ h)
  simp [lazyStep,mix,stay,follow,he,distribute,hn] at h

end LinearCycles.Kernel
end
