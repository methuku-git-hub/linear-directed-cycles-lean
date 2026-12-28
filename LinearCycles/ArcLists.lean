module

public import LinearCycles.TestIndex

/-! The lists of arcs controlled by each test. The budget of a directed
cut list uses both directions, even when a single list is empty. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
variable {W : Kernel V} {L B τ : ℝ} {D : Record.Decoder V}

abbrev Arc (V : Type) := V × V

def arcs (Z : Finset V) (W : Kernel V) :=
  (Z ×ˢ Z).filter fun e => W e.1 e.2 ≠ 0

def line (Z : Finset V) (W : Kernel V) (H : V → V → Prop) :=
  (arcs Z W).filter fun e => H e.1 e.2

def node (Z : Finset V) (W : Kernel V) (v : V) (d : Bool) :=
  line Z W fun i j => if d then i = v else j = v

def piece (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ) (Z : Finset V)
    (W : Kernel V) (a : Label V F) (b : Bool) :=
  line Z W (side X r D (10^9*L) Z a (b = true))

def mask (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ) (W : Kernel V)
    (l : Test Z A) : Finset (Arc V) :=
  match l.1 with
  | .inl i => node Z W i.val l.2
  | .inr a => piece X r D L Z W a.val l.2

def budget (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ) (W : Kernel V)
    (l : Test Z A) :=
  match l.1 with
  | .inl i => ∑ j ∈ Z, W i.val j
  | .inr a => portion (both X r D (10^9*L) Z a.val) Z W

def admissible (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L B : ℝ)
    (Z : Finset V) (W : Kernel V) (F : ℕ) :=
  univ.filter fun a : Label V F => Local X r a ∧
    B * (a.atSet.card : ℝ) ≤ 10^12*L * portion (both X r D (10^9*L) Z a) Z W

omit [Fintype V] in
theorem mem_arcs (e : Arc V) :
    e ∈ arcs Z W ↔ (e.1 ∈ Z ∧ e.2 ∈ Z) ∧ W e.1 e.2 ≠ 0 := by
  rw [arcs,mem_filter,mem_product]

omit [Fintype V] in
theorem mem_line (H : V → V → Prop) (e : Arc V) :
    e ∈ line Z W H ↔ e ∈ arcs Z W ∧ H e.1 e.2 := mem_filter

omit [Fintype V] in
theorem line_sum (H : V → V → Prop) :
    ∑ e ∈ line Z W H, W e.1 e.2 = portion H Z W := by
  rw [line,arcs,sum_filter,sum_filter,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : W i j = 0 <;> simp [h]

omit [Fintype V] in
theorem node_sum (v : V) (hv : v ∈ Z) (d : Bool) (h : (∑ j ∈ Z, W v j) = ∑ i ∈ Z, W i v) :
    ∑ e ∈ node Z W v d, W e.1 e.2 = ∑ j ∈ Z, W v j := by
  rw [node,line_sum,portion]
  cases d
  · simpa [hv] using h.symm
  rw [sum_comm]
  simp [hv]

theorem mask_sum (h : Network X r τ B Z W) (D : Record.Decoder V) (L : ℝ)
    (l : Test Z A) :
    (∑ e ∈ mask X r D L W l, W e.1 e.2) ≤ budget X r D L W l := by
  rcases l with ⟨v|a,d⟩
  · exact (node_sum v.val v.property d (h.balance v.val)).le
  simp only [mask,piece,line_sum,budget]
  apply cost_mono h.nonneg
  intro i _ j _ _ he
  unfold both
  cases d
  · exact Or.inr (by simpa using he)
  exact Or.inl (by simpa using he)

end LinearCycles.Tests
end
