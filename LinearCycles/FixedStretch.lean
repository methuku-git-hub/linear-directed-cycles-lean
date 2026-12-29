module

public import LinearCycles.StampScale

/-! Each exposed stretch includes its boundary vertices and the slots of every exposed piece. A translated core has the same site probabilities and charges when the query vertex is pulled back. -/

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
variable {s} {p : Plan} {g : Aut X} {x : List (Letters X p)} {i j a : ℕ}

def stretch (ht : VertexTransitive X) (e : V) (x : List (Letters X p)) (i j : ℕ) : Finset V :=
  ((Ico i (i+j+1)).image fun k => position ht e k x) ∪
    ((Ico i (i+j) ×ˢ (univ : Finset (Fin (p.radius+3)))).image (slotMap ht e p 1 x))

omit [Fintype V] in
theorem stretch_size : (stretch ht e x i j).card ≤ j*(p.radius+4)+1 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product,card_univ,Fintype.card_fin,Nat.card_Ico,Nat.card_Ico,
    show i+j+1-i = j+1 by omega,Nat.add_sub_cancel_left]
  exact le_of_eq (by ring)

omit [Fintype V] in
theorem stretch_pos (hl : i ≤ a) (hr : a ≤ i+j) :
    position ht e a x ∈ stretch ht e x i j :=
  mem_union_left _ (mem_image.mpr ⟨a,mem_Ico.mpr ⟨hl,by omega⟩,rfl⟩)

omit [Fintype V] in
theorem stretch_slot (hl : i ≤ a) (hr : a < i+j) (k : Fin (p.radius+3)) :
    slotVisit ht e p a k.val x ∈ stretch ht e x i j := by
  exact mem_union_right _ (mem_image.mpr ⟨(a,k),mem_product.mpr
    ⟨mem_Ico.mpr ⟨hl,hr⟩,mem_univ _⟩,by simp [slotMap,recording]⟩)

namespace Core
variable (b : s.Core)

def canonical : b.words := (s.family b.idx).witness b.key

def ends : Finset V :=
  stretch ht e (List.ofFn b.canonical.2) 0 b.left ∪
    stretch ht e (List.ofFn b.canonical.2) (b.R-b.right) b.right

theorem ends_size : b.ends.card ≤ (b.left+b.right)*(s.p.radius+4)+2 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add stretch_size stretch_size).trans ?_)
  exact le_of_eq (by ring)

def origin : s.Core := { b with frame := 1 }

theorem site_origin (v : V) :
    b.sites.site v = b.origin.sites.site (b.frame⁻¹ • v) := by
  unfold Sites.Family.site
  simp only [sites,CoreClass.sites,origin,throughSite,coreMap,slotMap,recording,one_smul,eq_inv_smul_iff]
  rfl

theorem fee_origin (D₂ : ℕ) (v : V) :
    b.sites.charge s.size D₂ v = b.origin.sites.charge s.size D₂ (b.frame⁻¹ • v) := by
  simp only [Sites.Family.charge,Sites.Family.mem_middle,b.site_origin]

end Core
end Selection

end LinearCycles.Pieces
end
