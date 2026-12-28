module

public import LinearCycles.RootMarks
public import LinearCycles.OverlapMoments

/-! Allow the witness to vary with the list, retaining the inverse graph order even after summing over its slot. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}
open Tests
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}
variable {offset : I → ℕ} {a₄ : I}
variable {qL qR : ℝ}
variable {θ : ℝ} {I' : Type} {U' : Finset I'} {z' : I' → V}
variable {Y : TransCut X p R c → Finset (Place p)}

def separatedRoot (ht : VertexTransitive X) (e : V) (U : Finset I) (pos : I → ℕ)
    (D : ℕ) (v : V) (Y : TransCut X p R c → Finset (Place p)) (o : TransCut X p R c) :=
  ∃ a ∈ Y o, stationSlots ht e o a = v ∧ awayFrom U pos D a.1

def withRoot (ht : VertexTransitive X) (e : V) (U : Finset I) (pos : I → ℕ)
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (D : ℕ) (v : V)
    (Y : TransCut X p R c → Finset (Place p)) (o : TransCut X p R c) :=
  if separatedRoot ht e U pos D v Y o then classMarks ht e U pos slotNo label o.1 o.2 else 0

omit [Fintype V] in
theorem withRoot_unit (ht : VertexTransitive X) (e : V) (U : Finset I) (pos : I → ℕ)
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (D : ℕ) (v : V)
    (Y : TransCut X p R c → Finset (Place p)) (o : TransCut X p R c) :
    0 ≤ withRoot ht e U pos slotNo label D v Y o ∧ withRoot ht e U pos slotNo label D v Y o ≤ 1 := by
  unfold withRoot
  split
  · exact markedAt_unit _ _ _ _ _ _ _ _ _
  exact ⟨le_rfl,zero_le_one⟩

def rootCost (r R C : ℕ) := 32*((r+3:ℕ):ℝ)*(R:ℝ)^(C+2)

theorem Selected.stationary_marks (s : Selected ht e p α ε H C u L b₀ w R)
    (hc : c.left < R) (v : V) (hy : ∀ o, Y o ⊆ coreSlots p R 1 0)
    (slotNo : I → Fin (p.radius+3)) (label : I → V)
    (hd : shortEnd u+2 ≤ D) (hs : Apart U₀ pos D) (hp : ∀ a ∈ U₀, pos a < R) :
    Fintype.card V * (stationLaw ht e p R c w).mean (withRoot ht e U₀ pos slotNo label D v Y) ≤
      rootCost p.radius R C * labelPrice p.radius α D^U₀.card := by
  let P := stationLaw ht e p R c w
  let S := (coreSlots p R 1 0).filter fun a => awayFrom U₀ pos D a.1
  let F := fun (a : Place p) (o : TransCut X p R c) =>
    rootedAt ht e p (markedAt ht e p U₀ pos slotNo label) v a.1 a.2 o.1 (List.ofFn o.2.2)
  let q := labelPrice p.radius α D
  have hq := labelPrice_pos p.radius α D
  have hm (o : TransCut X p R c) : withRoot ht e U₀ pos slotNo label D v Y o ≤ ∑ a ∈ S, F a o := by
    have hn (a) (_ : a ∈ S) : 0 ≤ F a o :=
      mul_nonneg (markedAt_unit _ _ _ _ _ _ _ _ _).1 (atVertex_unit _ _).1
    unfold withRoot
    split
    next h =>
      obtain ⟨a,ha,he,hh⟩ := h
      refine le_trans ?_ (single_le_sum hn (mem_filter.mpr ⟨hy o ha,hh⟩ : a ∈ S))
      change recording ht e p o.1 (List.ofFn o.2.2) a.1 a.2 = v at he
      unfold F
      rw [rootedAt,he,atVertex,ite_eq_left rfl,mul_one]
      exact le_rfl
    exact sum_nonneg hn
  refine (mul_le_mul_of_nonneg_left (P.mono hm) (Nat.cast_nonneg _)).trans ?_
  rw [Law.sum,Finset.mul_sum]
  have hh (a : Place p) (ha : a ∈ S) :
      Fintype.card V * P.mean (F a) ≤ 32*(R:ℝ)^(C+1)*q^U₀.card := by
    obtain ⟨hu,hv⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_product.mp hu).1
    exact s.one_root hc h₁ (by simpa using h₂) v a.2 slotNo label hd hs hp hv
  have hn : S.card ≤ R*(p.radius+3) := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [coreSlots,card_product,card_univ,Fintype.card_fin,Nat.card_Ico,Nat.sub_zero]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hq' : 0 < q := hq
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,rootCost,pow_succ _ (C+1)]
  unfold q
  ring

end LinearCycles.Pieces
end
