module

public import LinearCycles.FrameSymmetry

/-! Transport the root row to every vertex using an arbitrary frame.
Stabilizer invariance makes this unambiguous. Transitivity gives the column sums. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Kernel
variable {X : Digraph V} {e : V}

def shift (ht : VertexTransitive X) (e a : V) :=
  Classical.choose (automorphismGroup_transitive X ht e a)

omit [Fintype V] in
theorem shift_eq (ht : VertexTransitive X) (e a : V) : shift ht e a • e = a :=
  Classical.choose_spec (automorphismGroup_transitive X ht e a)

def moveRow (ht : VertexTransitive X) (e : V) (n : ℕ) : Kernel V :=
  fun a b => D.entry n ((shift ht e a)⁻¹ • b)

variable {D} (hf : D.Framed X e) (ht : VertexTransitive X)
include hf

omit [Fintype V] in
theorem Framed.move_row (ht : VertexTransitive X) (g : automorphismGroup X) (v : V) :
    D.moveRow ht e n (g • e) (g • v) = D.entry n v := by
  let h := (shift ht e (g • e))⁻¹ * g
  have hh : h • e = e := by
    unfold h
    rw [mul_smul,inv_smul_eq_iff,shift_eq]
  obtain ⟨s,hs⟩ := hf.fixed h hh
  change D.entry n ((shift ht e (g • e))⁻¹ • g • v) = _
  rw [← mul_smul]
  exact hs.entry n v

omit [Fintype V] in
theorem Framed.inv (ht : VertexTransitive X) (n : ℕ) :
    Sym X (D.moveRow ht e n) := by
  intro g a b
  let h : automorphismGroup X := ⟨g.toEquiv,g.map_arc⟩
  let u := shift ht e a
  let v := u⁻¹ • b
  have ha : u • e = a := shift_eq _ _ _
  have hb : u • v = b := smul_inv_smul _ _
  change D.moveRow ht e n (h • a) (h • b) = _
  conv_lhs => rw [← ha,← hb,← mul_smul,← mul_smul,hf.move_row]
  exact (show D.moveRow ht e n a b = D.entry n v by
    rw [← ha,← hb,hf.move_row]).symm

theorem Framed.col (ht : VertexTransitive X) (n : ℕ) (v : V) :
    ∑ a, D.moveRow ht e n a v = D.sigma n := by
  change Kernel.col (D.moveRow ht e n) v = _
  rw [← (hf.inv ht n).balance ht e v,← D.entry_sum n]
  unfold row moveRow
  exact Fintype.sum_equiv ((shift ht e e)⁻¹ : automorphismGroup X).val _ _ (fun _ => rfl)

theorem Framed.suffix (ht : VertexTransitive X) (n : ℕ) : D.Suffix n := by
  intro x v
  obtain ⟨g,_,hg⟩ := hf.move x
  refine ⟨fun u => D.moveRow ht e n (g • u) v,fun _ => D.entry_nonneg _ _,?_,?_⟩
  · exact le_of_eq ((Fintype.sum_equiv g.val _ (fun u => D.moveRow ht e n u v)
      (fun _ => rfl)).trans (hf.col ht n v))
  intro y
  obtain ⟨k,hk,he⟩ := hf.move (x++y)
  dsimp only
  rw [← hg,← hk]
  have hv : D.moveRow ht e n (k • e) v = D.entry n (k⁻¹ • v) := by
    simpa using hf.move_row (n := n) ht k (k⁻¹ • v)
  rw [hv]
  refine le_of_eq (avg_congr _ fun z _ => ?_)
  rw [atEnd,he,eq_inv_smul_iff]

end LinearCycles.Intervals.Model
end
