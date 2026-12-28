module

public import LinearCycles.LocalEnds
public import LinearCycles.SeamWitness
public import LinearCycles.TagAppend

/-! A triple of internal large tags cannot consist entirely of the two tags inserted at a splice. -/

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
theorem set_letter (J : p.sizes) (hi : i+1 < x.length) :
    (setTag (some J) x)[i]'(by simp; omega) = x[i]'(by omega) := by
  have he := List.getElem_of_eq (take_setTag (some J) hi)
    (i := i) (by simp; omega)
  simpa only [List.getElem_take] using he

omit [Fintype V] in
theorem old_letter (J : p.sizes) (hi : i < (joinedWord J x r' ++ y).length)
    (h₁ : i ≠ x.length-1) (h₂ : i ≠ x.length+r'.length-1) :
    (joinedWord J x r' ++ y)[i] ∈ x ++ r' ++ y := by
  unfold joinedWord at hi ⊢
  by_cases hl : i < (setTag (some J) x ++ setTag (some J) r').length
  · rw [List.getElem_append_left hl]
    simp only [List.length_append,setTag_length] at hl
    by_cases ha : i < x.length
    · rw [List.getElem_append_left (as := setTag (some J) x) (i := i) (by simpa using ha),set_letter J (by omega)]
      exact List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _))
    rw [List.getElem_append_right (as := setTag (some J) x) (i := i) (by simp; omega),set_letter J (by simp; omega)]
    exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _))
  rw [List.getElem_append_right (le_of_not_gt hl)]
  exact List.mem_append_right _ (List.getElem_mem _)

omit [Fintype V] in
theorem old_tag (hv : Violation p.sizes (mark (p := p)) (joinedWord J x r' ++ y)) :
    ∃ q ∈ p.sizes, x.length+r'.length+y.length ≤ q^10+2 ∧
      ∃ a ∈ x ++ r' ++ y, q ≤ mark (p := p) a := by
  obtain ⟨q,hq,S,hS,_,_,he⟩ := hv
  obtain ⟨hu,hl⟩ := mem_filter.mp hq
  rw [List.length_append,joined_length] at hl
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  have hlt : ({x.length-1,x.length+r'.length-1} : Finset ℕ).card < S.card := by
    rw [hcard]
    exact lt_of_le_of_lt (card_insert_le _ _) (by simp)
  obtain ⟨i,hi,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hout
  have hj : i < (joinedWord J x r' ++ y).length := by have := mem_range.mp (hsub hi); omega
  refine ⟨q,hu,hl,_,old_letter J hj hout.1 hout.2,?_⟩
  by_contra hn
  have hd : flag (large (mark (p := p)) q) (part (joinedWord J x r' ++ y) (i-0) (i-0+1)) = 0 := by
    rw [part,Nat.sub_zero,List.drop_take,Nat.add_sub_cancel_left,List.drop_eq_getElem_cons hj]
    change flag (large (mark (p := p)) q) [(joinedWord J x r' ++ y)[i]] = 0
    apply ite_eq_right
    rintro ⟨a,he',ha⟩
    cases he'
    exact hn ha
  exact zero_ne_one ((prod_eq_zero hi hd).symm.trans he)

end LinearCycles.Pieces
end
