module

public import LinearCycles.LabelBudget

/-! Successively remove a farthest labeled position. Separation forces the last gap to be long even when the remaining set is empty. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : LabelBudget ht e w τ dir N D β q₁)
    (slotNo : I → Fin (p.radius+3)) (label : I → V)

include s h

theorem LabelBudget.product (hn : N < R) (v : V) (hs : Apart U₀ pos D)
    (hp : ∀ a ∈ U₀, D ≤ pos a ∧ pos a ≤ N) :
    markedPay ht e w τ dir β U₀ pos slotNo label v (U₀.sup pos) ≤ q₁^U₀.card := by
  induction U₀ using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|he
    · rw [Finset.sup_empty,card_empty,pow_zero]
      exact (h.zero slotNo label pos v).le
    obtain ⟨a,ha,hm⟩ := exists_max_image A pos he
    have hmax : A.sup pos = pos a := le_antisymm (Finset.sup_le hm) (le_sup ha)
    let B := A.erase a
    let i := B.sup pos
    let j := pos a-i
    have sub : B ⊆ A := erase_subset _ _
    have he' : i ≤ pos a-D := by
      refine Finset.sup_le fun b hb => ?_
      have hu := hm b (sub hb)
      have hh := hs b (sub hb) a ha (mem_erase.mp hb).1
      have hg := h.gap
      omega
    have hj : D ≤ j := by have := hp a ha; unfold j; omega
    have hlen : pos a = i+j := by have := hp a ha; unfold j; omega
    have hv : ∀ b ∈ B, 1 ≤ pos b ∧ pos b ≤ i :=
      fun b hb => ⟨h.gap.trans (hp b (sub hb)).1,le_sup hb⟩
    have hl := hlen.ge.trans (hp a ha).2
    have hu := h.step s slotNo label hn v ha hv hlen hj hl
    have hh := ih B (erase_ssubset ha)
      (fun b hb c hc => hs b (sub hb) c (sub hc)) (fun b hb => hp b (sub hb))
    rw [hmax,hlen]
    refine hu.trans ((mul_le_mul_of_nonneg_right hh h.price).trans_eq ?_)
    rw [← pow_succ,show B.card+1 = A.card from card_erase_add_one ha]

end LinearCycles.Pieces
end
