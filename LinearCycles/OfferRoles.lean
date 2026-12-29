module

public import LinearCycles.CascadeStop
public import LinearCycles.BlockedCells

/-! Use a Boolean to treat rows and columns uniformly. Two arcs are adjacent when they share a center in any roles. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}

def port (src dst : E → V) (b : Bool) (x : E) := if b then src x else dst x

def endAt (b : Bool) (q : Cell E) := if b then q.2 else q.1

def fiber (src dst : E → V) (b : Bool) (v : V) :=
  univ.filter fun x => port src dst b x = v

def lineAt (O : Finset (Cell E)) (b : Bool) (x : E) := O.filter fun q => endAt b q = x

def rect (O : Finset (Cell E)) (b : Bool) (U W : Finset E) :=
  O.filter fun q => endAt b q ∈ U ∧ endAt (!b) q ∈ W

@[simp] theorem mem_fiber : x ∈ fiber src dst b v ↔ port src dst b x = v := by simp [fiber]

omit [Fintype E] in
theorem mem_line : q ∈ lineAt O b x ↔ q ∈ O ∧ endAt b q = x := mem_filter

omit [Fintype E] in
theorem mem_rect : q ∈ rect O b U W ↔ q ∈ O ∧ endAt b q ∈ U ∧ endAt (!b) q ∈ W := mem_filter

omit [Fintype E] in
theorem flip_rect (O : Finset (Cell E)) (b : Bool) (U W : Finset E) :
    rect O (!b) W U = rect O b U W := by ext; simp only [mem_rect,Bool.not_not]; tauto

omit [Fintype E] in
theorem cell_ext (b : Bool) {t : Cell E} (h : endAt b q = endAt b t)
    (h' : endAt (!b) q = endAt (!b) t) : q = t := by
  cases b
  · exact Prod.ext h h'
  exact Prod.ext h' h

theorem same_port (h : q ∈ cells src dst) (b : Bool) :
    port src dst (!b) (endAt (!b) q) = port src dst b (endAt b q) := by
  cases b
  · exact (mem_filter.mp h).2
  exact (mem_filter.mp h).2.symm

def adjacent (src dst : E → V) (x : E) :=
  univ.filter fun y => ∃ b c, port src dst b x = port src dst c y

theorem mem_adj : y ∈ adjacent src dst x ↔ ∃ b c, port src dst b x = port src dst c y := by
  simp [adjacent]

theorem adj_refl (src dst : E → V) (x : E) : x ∈ adjacent src dst x :=
  mem_adj.mpr ⟨true,true,rfl⟩

theorem adj_symm (src dst : E → V) : Symmetric (adjacent src dst) := by
  intro x y h
  obtain ⟨b,c,h⟩ := mem_adj.mp h
  exact mem_adj.mpr ⟨c,b,h.symm⟩

theorem fiber_clique (h : H ⊆ fiber src dst b v) : Clique (adjacent src dst) H :=
  fun _ hx _ hy => mem_adj.mpr ⟨b,b,(mem_fiber.mp (h hx)).trans (mem_fiber.mp (h hy)).symm⟩

theorem adj_degree {d : ℕ} (hd : ∀ b v, (fiber src dst b v).card ≤ d) (x : E) :
    (adjacent src dst x).card ≤ 4*d := by
  let A := fun a : Bool × Bool => fiber src dst a.2 (port src dst a.1 x)
  refine le_trans (price d (D := univ) (F := A) ?_ (fun _ _ => hd _ _)) (by simp)
  intro y hy
  obtain ⟨b,c,he⟩ := mem_adj.mp hy
  exact ⟨(b,c),mem_univ _,mem_fiber.mpr he.symm⟩

end LinearCycles.Cascade
end
