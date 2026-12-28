module

public import LinearCycles.CutRegularity

/-! An independent earlier retained walk can be appended at any selected
length. Its kernel is invariant, stochastic and supported within the claimed radius. -/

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

def tailKernel (ht : VertexTransitive X) (e : V) (p : Plan) (q : Edge X → ℝ) (m : ℕ) :=
  (model ht e p q).transition ht e m

theorem retained_span (ht : VertexTransitive X) (e : V) (p : Plan) (hq : q ∈ domain (Edge X))
    (n : ℕ) : Span X (walkRange p n) (tailKernel ht e p q n) := by
  intro v y h
  let g := Model.shift ht e v
  let D := model ht e p q
  have hh : D.entry n (g⁻¹ • y) ≠ 0 := (div_ne_zero_iff.mp h).1
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hu := right_ne_zero_of_mul hz
  dsimp only [atEnd] at hu
  split at hu
  next hv =>
    have hs : Supported ht e p.radius p.tags q (List.ofFn z) := raw_support (left_ne_zero_of_mul hz)
    have he := endpoint_range hq hs
    rw [List.length_ofFn] at he
    have hr := (reachWithin_invariant X (automorphismGroup_invariant X) g _ _ _).mpr he
    have hg : g • e = v := shift_eq ht e v
    change endpoint ht e (List.ofFn z) = g⁻¹ • y at hv
    rwa [hg,hv,smul_inv_smul] at hr
  exact False.elim (hu rfl)

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.tail_st (hi : i < R) :
    Stochastic X (tailKernel ht e p w i) :=
  (model ht e p w).transition_st ht (framed ht e p w) (s.advance.1 _ hi).1

theorem Selected.tail_span (hi : i < R) :
    Span X (walkRange p R) (tailKernel ht e p w i) :=
  fun _ _ hv => (retained_span ht e p s.valid i _ _ hv).mono (Nat.mul_le_mul_right _ hi.le)

theorem Selected.tail_atom (hi : i < R) (hl : Long α i) (v y : V) :
    tailKernel ht e p w i v y ≤ exp (-(α*i)/100) := by
  have hh := Model.atom (framed ht e p w) ht (tag_data ht e w s.plan.bounds) hl
    (fun k hk => s.advance.1 k (by omega)) s.plan.bounds.small
  exact (div_le_iff₀ (s.advance.1 _ hi).1).mpr (hh _)

end LinearCycles.Pieces
end
