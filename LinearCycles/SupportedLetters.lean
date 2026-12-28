module

public import LinearCycles.WalkMetric
public import LinearCycles.SlotReach

/-! A sampled word traces a directed walk with holds. Any two slots
of a single piece are at underlying distance at most the number of slots. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable {ht : VertexTransitive X} {P : Law T} {a : Letter X T}
variable {x : List (Letter X T)} {i j n : ℕ}
open Geometry

def Supported (ht : VertexTransitive X) (e : V) (r : ℕ) (P : Law T)
    (q : Edge X → ℝ) (x : List (Letter X T)) :=
  ∀ a ∈ x, (draw ht e r q P).mass a ≠ 0

theorem raw_support {z : Fin n → Letter X T} (hz : (raw (draw ht e r q P) n).mass z ≠ 0) :
    Supported ht e r P q (List.ofFn z) := by
  intro a ha
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
  exact fun he => hz (prod_eq_zero (mem_univ k) he)

theorem support_head (h : Supported ht e r P q (a::x)) : (draw ht e r q P).mass a ≠ 0 :=
  h _ List.mem_cons_self

theorem support_tail (h : Supported ht e r P q (a::x)) : Supported ht e r P q x :=
  fun _ ha => h _ (List.mem_cons_of_mem _ ha)

omit [Fintype V] in
theorem underlying {v w : V} (h : ReachWithin X n v w) :
    ReachWithin (undirected X) n v w :=
  h.map id (fun _ _ he => Or.inl he)

omit [Fintype V] in
theorem translate {v w : V} (g : Aut X) (h : ReachWithin (undirected X) n v w) :
    ReachWithin (undirected X) n (g • v) (g • w) :=
  h.map (g • ·) fun _ _ he => Or.imp (automorphismGroup_invariant X g _ _).mpr
    (automorphismGroup_invariant X g _ _).mpr he

variable (hq : q ∈ domain (Edge X)) (ha : (draw ht e r q P).mass a ≠ 0)
include hq ha

theorem slot_forward (hij : i ≤ j) :
    ReachWithin X (j-i) (slot e r a i) (slot e r a j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl _ _
  | succ j hj ih =>
    rw [show j+1-i = j-i+1 by omega]
    refine ih.trans ?_
    rcases slot_step ht hq ha j with he|he
    · rw [he]; exact .refl _ _
    exact .arc he

theorem within_piece (hi : i < r+3) (hj : j < r+3) :
    ReachWithin (undirected X) (r+3) (slot e r a i) (slot e r a j) := by
  rcases le_total i j with h|h
  · exact (underlying (slot_forward hq ha h)).mono (by omega)
  exact (reverse_underlying (underlying (slot_forward hq ha h))).mono (by omega)

theorem from_slot (hi : i < r+3) :
    ReachWithin (undirected X) (r+3) (slot e r a i) (step ht e a • e) := by
  rw [step_root,← slot_end ht hq ha]
  exact within_piece hq ha hi (by omega)

end LinearCycles.Pieces
end
