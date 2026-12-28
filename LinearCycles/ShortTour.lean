module

public import LinearCycles.CellCount

/-! A deterministic version of the last step at a fixed scale. The
available turns are short walks, represented by simple pieces within
their site sets. No independence of these pieces is needed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]
open DirectedCycles

variable {V X : Type} (src dst : E → V) (D : Digraph X)
  (point : E → X) (sites : E → E → Set X)

def meets (a b : Cell E) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.2 ∧
  ∃ v ∈ sites a.1 a.2, v ∈ sites b.1 b.2

def overlaps (a : Cell E) := (cells src dst).filter (meets sites a)

def incompatible (a b : Cell E) := Conflict src sites a.1 a.2 b.1 b.2

theorem incompat_symm (a b : Cell E) (h : incompatible src sites a b) :
    incompatible src sites b a := by
  obtain ⟨i,j,hi,hj,ha,hb,hc,hd,v,h₁,h₂⟩ := h
  exact ⟨j,i,hj,hi,ha.symm,hc.symm,hb.symm,hd.symm,v,h₂,h₁⟩

theorem incompat_count (A : Finset (Cell E)) (k : ℕ)
    (hk : ∀ q ∈ cells src dst, q ∉ A → (overlaps src dst sites q).card ≤ k)
    (a : Cell E) (ha : a ∈ safe src dst A) :
    ((safe src dst A).filter (incompatible src sites a)).card ≤ 25*k := by
  let F := fun p => (overlaps src dst sites p).biUnion (window src)
  have hf (p) (hp : p ∈ window src a) : (F p).card ≤ k*5 := by
    obtain ⟨h,h'⟩ := safe_of_mem src dst ha p hp
    exact (expand src _).trans (Nat.mul_le_mul_right _ (hk p h h'))
  refine le_trans (price (k*5) (D := window src a) (F := F) ?_ hf) ?_
  · intro b hb
    obtain ⟨hb,i,j,hi,hj,hq⟩ := mem_filter.mp hb
    have hj' : (b.1,j) ∈ window src b := (in_window src b _).mpr ⟨rfl,hj⟩
    exact ⟨(a.1,i),(in_window src a _).mpr ⟨rfl,hi⟩,mem_biUnion.mpr
      ⟨(b.1,j),mem_filter.mpr ⟨(safe_of_mem src dst hb _ hj').1,hq⟩,window_symm src hj'⟩⟩
  exact (Nat.mul_le_mul_right (k*5) (window_size src a)).trans (by omega)

theorem short_tour (hE : 4 ≤ Fintype.card E) (hc : Crosses src dst)
    (π : Perm E) (hπ : ∀ i, src (π i) = dst i)
    (A : Finset (Cell E)) (t M b k : ℕ)
    (ht : 4 ≤ t)
    (hd : ∀ j, t+1 ≤ (exits src (src j)).card ∧ (exits src (src j)).card ≤ M)
    (hr : ∀ i, (row A i).card ≤ b) (hv : ∀ j, (col A j).card ≤ b)
    (hb : 160*b ≤ t) (he : 1600*M*k ≤ t^2)
    (hw : ∀ q ∈ cells src dst, q ∉ A → q.1 ≠ q.2 ∧
      ∃ l, Piece D (sites q.1 q.2) (point q.1) (point q.2) l)
    (hk : ∀ q ∈ cells src dst, q ∉ A → (overlaps src dst sites q).card ≤ k) :
    ∃ C : Cycle D, Fintype.card E ≤ C.length := by
  let S := safe src dst A
  have ha (p) : 16 * (singles (cells src dst \ S) p).card ≤ t := by
    have hu := unsafe_count src dst A b hr hv p
    unfold S
    omega
  have h₀ (a : Cell E) : ¬ incompatible src sites a a := by
    rintro ⟨_,_,_,_,ha,_⟩
    exact ha rfl
  obtain ⟨σ,hσ,h₁,h₂⟩ := compatible src dst S (incompatible src sites) π hπ
    (incompat_symm src sites) h₀ t (2*M) (25*k) ht (fun j => (hd j).1) ha
    (cells_incidence src dst π hπ M (fun j => (hd j).2) S sdiff_subset)
    (incompat_count src dst sites A k hk) (by convert he using 1; ring)
  refine route src dst D point sites hE hc σ hσ ?_ (fun i j _ => h₂ i j)
  intro i a hn
  have h := safe_of_mem src dst (h₁ i) (i,a)
    ((in_window src _ _).mpr ⟨rfl,hn⟩)
  exact hw _ h.1 h.2

end LinearCycles.Tour
end
