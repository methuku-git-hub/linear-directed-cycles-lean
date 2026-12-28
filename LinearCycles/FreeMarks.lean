module

public import LinearCycles.CoreMarks
public import LinearCycles.FreeSide

/-! Read the prescribed labels from the witness outwards. Restore the unused tail by summing its full transition row or column. -/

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

theorem Selected.free_marks (s : Selected ht e p α ε H C u L b₀ w R)
    (hn : N < R) (hd : shortEnd u+2 ≤ D) (dir : Bool) (v : V)
    (slotNo : I → Fin (p.radius+3)) (label : I → V)
    (hs : Apart U₀ pos D) (hp : ∀ a ∈ U₀, D ≤ pos a ∧ pos a ≤ N) :
    freePay ht e p w dir N v (markTest ht e p U₀ pos slotNo label dir) ≤
      2*labelPrice p.radius α D ^ U₀.card := by
  let i := U₀.sup pos
  have hi : i ≤ N := Finset.sup_le fun a ha => (hp a ha).2
  have hv (a) (ha : a ∈ U₀) : 1 ≤ pos a ∧ pos a ≤ i :=
    ⟨le_trans (by omega : 1 ≤ D) (hp _ ha).1,le_sup (f := pos) ha⟩
  have h := s.free_labels dir hn hd
  have hh := h.product s slotNo label hn v hs hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  have ha := marks_nn ht e p U₀ pos slotNo label dir
  have hu : ∀ g x, 0 ≤ oneTest X p g x := fun _ _ => zero_le_one
  have hr := s.free_one (by omega : N-i < R) dir
  rw [markedPay,one_mul,← mul_one (readPay _ _ _ _ dir _ _ _)]
  cases dir
  · conv_lhs => rw [← Nat.sub_add_cancel hi]
    exact s.reverse_product h.factor hu ha ha (by omega : N-i+i < R)
      (fun g x y _ hy => by
        rw [show oneTest X p g x = 1 from rfl,one_mul]
        exact marks_suffix ht e slotNo label g hv x hy.ge)
      (marks_covariant _ _ _ _ _ _ _ _) (fun b => (hr b).le) v
  conv_lhs => rw [← show i+(N-i) = N by omega]
  exact s.forward_product h.factor ha hu ha (by omega : i+(N-i) < R)
    (fun g x y hx _ => by
      rw [show oneTest X p (g * frame ht e x) y = 1 from rfl,mul_one]
      exact marks_prefix ht e slotNo label g hv hx.ge y)
    (fun _ _ => rfl) (fun b => (hr b).le) _

end LinearCycles.Pieces
end
