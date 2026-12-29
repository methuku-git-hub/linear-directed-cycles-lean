module

public import LinearCycles.ArcWatch
public import LinearCycles.ProductTest

/-! Remove the charge at any site reserved by either arc. A remaining positive contribution still pays the same minimum. Its only inputs are the two arcs and the corresponding seed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}
variable (Z : Finset V) (W : Kernel V) (T : Triple V) (F : A → V → ℝ) (d : ℝ)
  (H : Arc V → Choice X → Finset V)

def thin (q : Turn V) (v : V) (x : Draw X A) :=
  if v ∈ H q.1 (choices x q.1) ∨ v ∈ H q.2 (choices x q.2) then 0
  else load Z W T (fun z => F z v) x q / d

omit [Fintype V] in
theorem end_rank (q : Turn V) : (ends q).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

omit [Fintype V] in
theorem coords_disjoint (q t : Turn V) (h : Disjoint (ends q) (ends t)) :
    Disjoint (coordinates q) (coordinates t) := by
  have hd : q ≠ t := by
    rintro rfl
    exact disjoint_left.mp h (show q.1 ∈ ends q by simp [ends]) (by simp [ends])
  simp [coordinates,ends] at h ⊢
  tauto

omit [Fintype V] [Fintype A] in
theorem thin_dep (q : Turn V) (v : V) :
    Depends (coordinates q) (thin Z W T F d H q v) := by
  intro x y h
  simp only [thin,load,record_local Z W T q h,choices,
    h (.inl q.1) (by simp [coordinates]),h (.inl q.2) (by simp [coordinates])]
  rfl

variable {Z W T F d}
omit [Fintype V] [Fintype A] in
theorem thin_range (hd : 0 ≤ d) (hn : ∀ z v, 0 ≤ F z v) (q : Turn V) (v : V) (x : Draw X A) :
    0 ≤ thin Z W T F d H q v x ∧
    thin Z W T F d H q v x ≤ load Z W T (fun z => F z v) x q / d := by
  have he : 0 ≤ load Z W T (fun z => F z v) x q / d := div_nonneg (load_nn (fun z => hn z v)) hd
  unfold thin
  split <;> simp [he]

omit [Fintype V] [Fintype A] in
theorem thin_floor (hd : 0 < d) (hf : ∀ z v, F z v ≠ 0 → L ≤ F z v) (q : Turn V) (v : V)
    (ht : thin Z W T F d H q v x ≠ 0) :
    L/d ≤ thin Z W T F d H q v x ∧ (ends q).Nonempty := by
  refine ⟨?_,q.1,by simp [ends]⟩
  unfold thin load at ht ⊢
  split
  next h => exact (ht (ite_eq_left h)).elim
  next h =>
    rw [ite_eq_right h] at ht
    cases he : record Z W T q x with
    | none => simp [he,Paths.extend] at ht
    | some z =>
      rw [he] at ht
      exact div_le_div_of_nonneg_right (hf z v (div_ne_zero_iff.mp ht).1) hd.le

end LinearCycles.Sampling
end
