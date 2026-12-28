module

public import LinearCycles.ActionWord

/-! Record the lazy endpoint and follow a translated directed simple path,
padding at the destination. Every position transforms with the frame. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Tests
variable {u v : V}

def padAt (X : Digraph V) (r : ℕ) (u v : V) (i : ℕ) := ((route X r u v)[i]?).getD v

omit [Fintype V] in
theorem padded_start (h : ReachWithin X r u v) : padAt X r u v 0 = u := by
  rw [padAt,← List.head?_eq_getElem?,(route_piece h).head,Option.getD_some]

omit [Fintype V] in
theorem padded_end (h : ReachWithin X r u v) {i : ℕ} (hi : r ≤ i) :
    padAt X r u v i = v := by
  have hl := route_len X r u v
  rw [padAt]
  by_cases he : (route X r u v).length ≤ i
  · simp [List.getElem?_eq_none he]
  have ht := (route_piece h).last
  rw [List.getLast?_eq_getElem?,show (route X r u v).length-1=i by omega] at ht
  rw [ht,Option.getD_some]

omit [Fintype V] in
theorem padded_step (h : ReachWithin X r u v) (i : ℕ) :
    padAt X r u v i = padAt X r u v (i+1) ∨ X (padAt X r u v i) (padAt X r u v (i+1)) := by
  by_cases hi : i+1 < (route X r u v).length
  · right
    unfold padAt
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hi,
      Option.getD_some,Option.getD_some]
    exact (route_piece h).chain.getElem i hi
  left
  unfold padAt
  rw [List.getElem?_eq_none (by omega : (route X r u v).length ≤ i+1)]
  by_cases ht : (route X r u v).length ≤ i
  · simp [List.getElem?_eq_none ht]
  have he := (route_piece h).last
  rw [List.getLast?_eq_getElem?,show (route X r u v).length-1=i by omega] at he
  simp [he]

def slot (e : V) (r : ℕ) (a : Letter X T) : ℕ → V
  | 0 => e
  | i+1 => a.1.2 • padAt X r (a.1.2⁻¹ • a.1.1.1) (a.1.2⁻¹ • a.1.1.2) i

omit [Fintype V] [Fintype T] in
theorem slot_rotate (g : Aut X) (he : g • e = e) (r : ℕ) (a : Letter X T) (i : ℕ) :
    slot e r (rotate g a) i = g • slot e r a i := by
  cases i with
  | zero => exact he.symm
  | succ i =>
    change (g*a.1.2) • padAt X r ((g*a.1.2)⁻¹ • (g • a.1.1.1))
      ((g*a.1.2)⁻¹ • (g • a.1.1.2)) i = _
    rw [mul_inv_rev,mul_smul,mul_smul,mul_smul,inv_smul_smul,inv_smul_smul,slot]

variable (ht : VertexTransitive X) (hq : q ∈ domain (Edge X))
variable {P : Law T} {a : Letter X T} (h : (draw ht e r q P).mass a ≠ 0)
include h hq

theorem slot_end : slot e r a (r+1) = a.1.1.2 := by
  have hr := (supported ht hq h).2
  have hu := (reachWithin_invariant X (automorphismGroup_invariant X) a.1.2⁻¹ r _ _).mpr hr
  rw [slot,padded_end hu le_rfl,smul_inv_smul]

theorem slot_step (i : ℕ) :
    slot e r a i = slot e r a (i+1) ∨ X (slot e r a i) (slot e r a (i+1)) := by
  obtain ⟨hh,hr⟩ := supported ht hq h
  have hu := (reachWithin_invariant X (automorphismGroup_invariant X) a.1.2⁻¹ r _ _).mpr hr
  cases i with
  | zero => simpa only [slot,padded_start hu,smul_inv_smul] using hh
  | succ i =>
    simp only [slot]
    exact (padded_step hu i).imp (congrArg (a.1.2 • ·)) (automorphismGroup_invariant X a.1.2 _ _).mpr

end LinearCycles.Pieces
end
