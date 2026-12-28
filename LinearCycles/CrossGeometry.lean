module

public import LinearCycles.OuterSlots

/-! Combine the slot-pair estimates before applying the cut estimate. This pays for the metric ball inside the isolated-word probability. -/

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
variable {j₁ : Fin ((cutWindow B R).right+1)}
open Geometry
variable {Y₀ : List (Letters X p) → V} {S₀ : List (Letters X p) → Finset V}
variable {i₀ : Pair p.radius}

def closeWord (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (x : List (Letters X p)) : ℝ :=
  if ∃ i : Pair p.radius, last ht e p.radius i x ∈ vicinity ht e p w n i x then 1 else 0

def slotPrice (p : Plan) (α : ℝ) (n : ℕ) :=
  (↑((p.radius+3)^2:ℕ):ℝ)*8*exp (-(α*n)/1000)

theorem close_unit (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (x : List (Letters X p)) :
    0 ≤ closeWord ht e p w n x ∧ closeWord ht e p w n x ≤ 1 := by
  unfold closeWord; split <;> norm_num

theorem close_sum (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (x : List (Letters X p)) :
    closeWord ht e p w n x ≤ ∑ i : Pair p.radius, closeSlot ht e w n i x := by
  have hp (i : Pair p.radius) : 0 ≤ closeSlot ht e w n i x := by unfold closeSlot; split <;> norm_num
  unfold closeWord
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact le_trans (le_of_eq (ite_eq_left hi).symm)
      (single_le_sum (f := fun i => closeSlot ht e w n i x) (fun i _ => hp i) (mem_univ i))
  exact sum_nonneg fun i _ => hp i

theorem Selected.close_bound (s : Selected ht e p α ε H C u L b w R)
    (hn : p.cutoff ≤ n) (hl : n ≤ 3*l) (hl' : l < R) (z y : List (Letters X p)) :
    (model ht e p w).keptAvg l (fun x => closeWord ht e p w n (z++x++y)) ≤ slotPrice p α n := by
  let D := model ht e p w
  refine le_trans (D.kept_mono (fun x _ => close_sum ht e p w n (z++x++y))) ?_
  rw [D.kept_sum _ _ (fun i x => closeSlot ht e w n i (z++x++y))]
  refine le_trans (sum_le_sum fun i _ => s.slot_bound hn hl hl' i z y) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,slotPrice]
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,sq,mul_assoc]
  exact le_rfl

def crossAlpha (α : ℝ) (C B : ℕ) := α/(localDegree C B:ℝ)

theorem cross_pos (C B : ℕ) (ha : 0 < α) : 0 < crossAlpha α C B := by
  unfold crossAlpha localDegree
  positivity

theorem cross_le (C B : ℕ) (ha : 0 ≤ α) : crossAlpha α C B ≤ α := by
  unfold crossAlpha
  exact div_le_self ha (by exact_mod_cast (show 1 ≤ localDegree C B by unfold localDegree; omega))

theorem slot_rate (p : Plan) (C B n : ℕ) (ha : 0 ≤ α) :
    slotPrice p α n ≤ slotPrice p (crossAlpha α C B) n ∧
    slotPrice p α n ≤ (slotPrice p (crossAlpha α C B) n)^(localDegree C B) := by
  have hh : 1 ≤ localDegree C B := by unfold localDegree; omega
  have hp : 0 < (localDegree C B:ℝ) := by exact_mod_cast hh
  have hs : 1 ≤ (↑((p.radius+3)^2:ℕ):ℝ)*8 := by
    exact_mod_cast (by have : 1 ≤ (p.radius+3)^2 := one_le_pow₀ (by omega)
                       omega : 1 ≤ (p.radius+3)^2*8)
  unfold slotPrice
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (cross_le C B ha) (Nat.cast_nonneg (α := ℝ) n)]
  rw [mul_pow,← exp_nat_mul,show (localDegree C B:ℝ)*(-(crossAlpha α C B*n)/1000) =
    -(α*n)/1000 by unfold crossAlpha; field_simp]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by omega)) (exp_pos _).le

end LinearCycles.Pieces
end
