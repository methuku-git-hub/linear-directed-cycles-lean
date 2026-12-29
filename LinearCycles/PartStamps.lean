module

public import LinearCycles.FixedStretch

/-! Record fixed stretches and reserved sites in their original frame. A constituent charges one unit for each such site, in addition to the inflated charge at weak and medium sites. -/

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
namespace Constituent
variable (z : s.Constituent)

def plain : s.Constituent → Finset V
  | .short i _ y => stretch ht e (List.ofFn y.2.2.2) 0 (len i.val)
  | .tail y => stretch ht e (List.ofFn y.2) 0 s.tailSize
  | .exterior b _ => b.ends ∪ b.origin.sites.reserved s.size

def stamps := z.plain.image fun v => z.frame • v

theorem mem_stamps (v : V) : v ∈ z.stamps ↔ z.frame⁻¹ • v ∈ z.plain := by
  rw [stamps,mem_image]
  exact ⟨fun ⟨u,hu,h⟩ => (eq_inv_smul_iff.mpr h) ▸ hu,
    fun h => ⟨_,h,smul_inv_smul _ _⟩⟩

theorem plain_base : z.base.plain = z.plain := by cases z <;> rfl
theorem frame_base : z.base.frame = 1 := by cases z <;> rfl

theorem mem_base (v : V) : v ∈ z.stamps ↔ z.frame⁻¹ • v ∈ z.base.stamps := by
  simp only [mem_stamps,plain_base,frame_base,inv_one,one_smul]

theorem exterior_mem (b : s.Core) (j : s.lastCut b.idx) (v : V) :
    v ∈ (exterior b j).stamps ↔ b.frame⁻¹ • v ∈ b.ends ∨ v ∈ b.sites.reserved s.size := by
  rw [mem_stamps,plain,mem_union,frame,Sites.Family.mem_reserved,Sites.Family.mem_reserved,b.site_origin]

def middleFee (D₂ : ℕ) (v : V) := onCore (fun b : s.Core => b.sites.charge s.size D₂ v) z

theorem middle_nn (D₂ : ℕ) (v : V) : 0 ≤ z.middleFee D₂ v := by
  refine onCore_nn (fun b => ?_) _
  unfold Sites.Family.charge
  split
  · exact mul_nonneg (by unfold Sites.inflation; positivity) (b.sites.site_unit _).1
  exact le_rfl

def price (D₂ : ℕ) (v : V) : ℝ :=
  (if v ∈ z.stamps then 1 else 0) + z.middleFee D₂ v

theorem price_origin (D₂ : ℕ) (v : V) : z.price D₂ v = z.base.price D₂ (z.frame⁻¹ • v) := by
  unfold price
  simp only [z.mem_base v]
  congr 1
  cases z with
  | short => rfl
  | tail => rfl
  | exterior b _ => exact b.fee_origin D₂ v

theorem price_nn (D₂ : ℕ) (v : V) : 0 ≤ z.price D₂ v :=
  add_nonneg (by split <;> norm_num) (z.middle_nn D₂ v)

theorem price_cover (D₂ : ℕ) (v : V) (h : v ∈ z.stamps) : 1 ≤ z.price D₂ v := by
  rw [price,ite_eq_left h]
  exact le_add_of_nonneg_right (z.middle_nn D₂ v)

end Constituent
end Selection

end LinearCycles.Pieces
end
