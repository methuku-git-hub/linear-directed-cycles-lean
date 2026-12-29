module

public import LinearCycles.SparsePermutations
public import LinearCycles.SwitchThree

/-! Attach optional exits in pairs and use a sparse permutation family at each center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}

def primary (src : E → V) (m : E → Prop) (v : V) := univ.filter fun x => src x = v ∧ m x
def extra (src : E → V) (m : E → Prop) (v : V) := univ.filter fun x => src x = v ∧ ¬ m x

@[simp] theorem mem_primary : x ∈ primary src m v ↔ src x = v ∧ m x := by simp [primary]
@[simp] theorem mem_extra : x ∈ extra src m v ↔ src x = v ∧ ¬ m x := by simp [extra]

structure Wiring (src : E → V) (m : E → Prop) where
  turn : ∀ v, Mix.Maps ↥(primary src m v)
  sparse : ∀ v, Mix.Sparse (turn v)
  place : ∀ v, ↥(extra src m v) ↪ ↥(primary src m v) × Bool

theorem wiring_exists (h : ∀ v, (extra src m v).card ≤ 2*(primary src m v).card) :
    Nonempty (Wiring src m) := by
  choose σ hs using fun v => Mix.exists_sparse ↥(primary src m v)
  refine ⟨⟨σ,hs,fun v => Classical.choice (Function.Embedding.nonempty_of_card_le ?_)⟩⟩
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe,mul_comm]
  exact h v

namespace Wiring
variable (w : Wiring src m)

def target (j : Mix.Label) (x : E) :=
  if h : m x then (w.turn (src x) j ⟨x,mem_primary.mpr ⟨rfl,h⟩⟩).val else x

def position (x : E) : E × Bool :=
  if h : m x then (x,false) else
    let z := w.place (src x) ⟨x,mem_extra.mpr ⟨rfl,h⟩⟩
    (z.1.val,z.2)

def parent (x : E) := (w.position x).1

theorem at_primary (j : Mix.Label) (hx : x ∈ primary src m v) :
    w.target j x = (w.turn v j ⟨x,hx⟩).val := by
  obtain ⟨he,h⟩ := mem_primary.mp hx
  subst v
  rw [target,dite_eq_left h]

theorem at_extra (hx : x ∈ extra src m v) :
    w.position x = ((w.place v ⟨x,hx⟩).1.val,(w.place v ⟨x,hx⟩).2) := by
  obtain ⟨he,h⟩ := mem_extra.mp hx
  subst v
  rw [position,dite_eq_right h]

theorem target_info (j : Mix.Label) (hx : m x) :
    src (w.target j x) = src x ∧ m (w.target j x) := by
  rw [w.at_primary j (mem_primary.mpr ⟨rfl,hx⟩)]
  exact mem_primary.mp (Subtype.property _)

theorem target_injective (j : Mix.Label) {x y : E} (hx : m x) (hy : m y)
    (he : w.target j x = w.target j y) : x = y := by
  have hs := (w.target_info j hx).1.symm.trans ((congrArg src he).trans (w.target_info j hy).1)
  rw [w.at_primary j (mem_primary.mpr ⟨hs,hx⟩),
      w.at_primary j (mem_primary.mpr ⟨rfl,hy⟩)] at he
  exact congrArg Subtype.val ((w.turn (src y) j).injective (Subtype.ext he))

end Wiring

end LinearCycles.Tour
end
