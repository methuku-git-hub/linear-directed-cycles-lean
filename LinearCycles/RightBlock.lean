module

public import LinearCycles.LeftBlock

/-! At a fixed trajectory, each possible final cut that leaves enough pieces for a test gives a different positive starting position. -/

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
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}

def backSet (a : Window) (l R : ℕ) :=
  (univ.filter fun j : Fin (a.right+1) => j.val+l < R).image (fun j => R-j.val-l)

theorem back_size (a : Window) : (backSet a l R).card ≤ a.right+1 := by
  refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
  simp

theorem back_valid (hk : k ∈ backSet a l R) : 1 ≤ k ∧ k+l ≤ R := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  have := (mem_filter.mp hj).2
  omega

omit [Fintype V] in
theorem right_visit (hl₀ : 0 < l) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (z : CutWord X p R a)
    (j : Fin (a.right+1)) :
    probe false l F (cutWord j z) ≤
      if j.val+l < R then visit (p := p) F l z.2 (R-j.val-l) else 0 := by
  have he : R-j.val ≤ (List.ofFn z.2).length := by simp
  have hh : (cutWord j z).length = R-j.val-(z.1.val+1) := part_length _ _ he
  unfold probe
  split
  next hl =>
    by_cases h : 0 < l
    · rw [ite_eq_left (by omega : j.val+l < R),portion,visit,hh]
      simp only [cutWord,part,Bool.false_eq_true,ite_false,List.drop_drop]
      rw [show z.1.val+1+(R-j.val-(z.1.val+1)-l) = R-j.val-l by omega,
        Nat.sub_add_cancel (by omega : l ≤ R-j.val)]
    omega
  split
  · exact (hF _).1
  exact le_rfl

omit [Fintype V] in
theorem right_sum (hl : 0 < l) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (z : CutWord X p R a) :
    (∑ j : Fin (a.right+1), probe false l F (cutWord j z)) ≤
      ∑ k ∈ backSet a l R, visit (p := p) F l z.2 k := by
  unfold backSet
  rw [sum_image, sum_filter]
  · exact sum_le_sum fun j _ => right_visit hl hF z j
  intro x hx y hy he
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hy).2
  apply Fin.ext
  dsimp only at he
  omega

end LinearCycles.Pieces
end
