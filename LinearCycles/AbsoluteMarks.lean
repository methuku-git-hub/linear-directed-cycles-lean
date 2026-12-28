module

public import LinearCycles.LabelCosts

/-! Keep the positions of the pieces in original coordinates. Tests on a subword use the distance from a chosen boundary with one-based indexing. -/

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

def fromEnd (dir : Bool) (i j a : ℕ) := if dir then a+1-i else j-a

def markedAt (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3))
    (label : I → V) : WordTest X p :=
  fun g x => ∏ a ∈ U, atVertex (label a) (recording ht e p g x (pos a) (slotNo a))

omit [Fintype V] in
theorem markedAt_unit (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3)) (label : I → V)
    (g : Aut X) (x : List (Letters X p)) :
    0 ≤ markedAt ht e p U pos slotNo label g x ∧ markedAt ht e p U pos slotNo label g x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (atVertex_unit _ _).1,
    prod_le_one₀ (fun _ _ => (atVertex_unit _ _).1) (fun _ _ => (atVertex_unit _ _).2)⟩

omit [Fintype V] in
theorem markedAt_subset (ht : VertexTransitive X) (e : V) (p : Plan)
    (pos : I → ℕ) (slotNo : I → Fin (p.radius+3)) (label : I → V)
    (g : Aut X) (x : List (Letters X p)) (h : U₀ ⊆ Z₁) :
    markedAt ht e p Z₁ pos slotNo label g x ≤ markedAt ht e p U₀ pos slotNo label g x := by
  unfold markedAt
  rw [← prod_sdiff h]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => (atVertex_unit _ _).1)
    (prod_le_one₀ (fun _ _ => (atVertex_unit _ _).1) (fun _ _ => (atVertex_unit _ _).2))

theorem Apart.from_end (h : Apart U₀ pos D) (dir : Bool)
    (hp : ∀ a ∈ U₀, i ≤ pos a ∧ pos a < j) :
    Apart U₀ (fun a => fromEnd dir i j (pos a)) D := by
  intro a ha b hb he
  have := h _ ha _ hb he
  have hu := hp _ ha
  have hv := hp _ hb
  cases dir <;> simp only [fromEnd,Bool.false_eq_true,ite_false,ite_true] <;> omega

variable (ht : VertexTransitive X) (e : V) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (g : Aut X)
    (hp : ∀ a ∈ U₀, i ≤ pos a ∧ pos a < j)
include hp

omit [Fintype V] in
theorem markedAt_part (dir : Bool) (hj : j ≤ x.length) :
    markedAt ht e p U₀ pos slotNo label g x =
      markTest ht e p U₀ (fun a => fromEnd dir i j (pos a)) slotNo label dir
        (g * frame ht e (x.take i)) (part x i j) := by
  refine prod_congr rfl fun a ha => ?_
  obtain ⟨h₁,h₂⟩ := hp a ha
  have he : readIndex dir (part x i j).length (fromEnd dir i j (pos a)) = pos a-i := by
    rw [part_length _ _ hj]
    cases dir <;> simp only [readIndex,fromEnd,ite_true,Bool.false_eq_true,ite_false] <;> omega
  rw [recording,visit_subword ht e h₁ h₂ hj,he,mul_smul]

omit hp [Fintype V] in
theorem markedAt_pull (x : List (Letters X p)) :
    markedAt ht e p U₀ pos slotNo label g x =
      markedAt ht e p U₀ pos slotNo (fun a => g⁻¹ • label a) 1 x := by
  simp only [markedAt,recording,one_smul,atVertex,eq_inv_smul_iff]
  rfl

end LinearCycles.Pieces
end
