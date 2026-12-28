module

public import LinearCycles.MarkPrice
public import LinearCycles.OldTag

/-! A high mark found in any short prefix or suffix contributes at least one to the corresponding count. -/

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
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}
variable {P : Law T} {G : T → List (Letters X p)} {D : Model (Letters X p) V}
variable {side : Bool}
variable {J : p.sizes} {y z' r' : List (Letters X p)} {m₀ : ℕ}

omit [Fintype V] in
theorem mark_single {a : Letters X p} (ha : m₀ ≤ mark (p := p) a) :
    largeMark m₀ [a] = 1 := by
  exact ite_eq_left (show ∃ b, [a] = [b] ∧ large (mark (p := p)) m₀ b from ⟨a,rfl,ha⟩)

omit [Fintype V] in
theorem mark_prefix (hx : x.length < R) (hl : l ≤ m₀^10+2)
    {a : Letters X p} (h : a ∈ x.take l) (ha : m₀ ≤ mark (p := p) a) :
    1 ≤ markCount R true m₀ x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at ha
  have hi' := hi
  rw [List.length_take] at hi'
  have hm : i+1 ∈ markRange R m₀ := mem_Icc.mpr ⟨by omega,by omega⟩
  refine le_trans ?_ (single_le_sum (f := fun l => probe true l (innerMark true m₀) x)
    (fun _ _ => (probe_unit (inner_unit _ _) _ _ _).1) hm)
  simp only [probe,portion,ite_true,ite_eq_left (show i+1 ≤ x.length by omega),innerMark,
    Bool.not_true,Bool.false_eq_true,ite_false,List.length_take,min_eq_left (show i+1 ≤ x.length by omega)]
  rw [ite_eq_left (by omega),Nat.add_sub_cancel,List.drop_take,Nat.add_sub_cancel_left,
    List.drop_eq_getElem_cons (by omega : i < x.length)]
  exact (mark_single ha).ge

omit [Fintype V] in
theorem mark_suffix (hx : x.length < R) (hl : (x.drop l).length ≤ m₀^10+2)
    {a : Letters X p} (h : a ∈ x.drop l) (ha : m₀ ≤ mark (p := p) a) :
    1 ≤ markCount R false m₀ x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_drop] at ha
  rw [List.length_drop] at hi hl
  have hm : x.length-(l+i) ∈ markRange R m₀ := mem_Icc.mpr ⟨by omega,by omega⟩
  refine le_trans ?_ (single_le_sum (f := fun l => probe false l (innerMark false m₀) x)
    (fun _ _ => (probe_unit (inner_unit _ _) _ _ _).1) hm)
  simp only [probe,portion,ite_eq_left (Nat.sub_le _ _),Bool.false_eq_true,ite_false,innerMark,
    Bool.not_false,ite_true,Nat.sub_sub_self (by omega : l+i ≤ x.length),List.length_drop]
  rw [ite_eq_left (by omega),List.drop_eq_getElem_cons (by omega : l+i < x.length)]
  exact (mark_single ha).ge

end LinearCycles.Pieces
end
