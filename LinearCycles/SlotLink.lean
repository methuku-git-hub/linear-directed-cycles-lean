module

public import LinearCycles.LevelCycle
public import LinearCycles.ReturnAlternative

/-! All the slots of a letter lie at the same level. The translated steps therefore give a link in the relation used for cyclic trimming. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
    {x : List (Letters X p)} {i j n : ℕ} {A : Levels V} {g : Aut X}

omit [Fintype V] in
theorem steps_link {f : ℕ → V} {k : ℕ}
    (hf : ∀ a ≤ n, A (f a) k)
    (hs : ∀ a < n, f a = f (a+1) ∨ X (f a) (f (a+1))) :
    A.link X (f 0) (f n) := by
  refine ⟨⟨k,hf _ (Nat.zero_le _)⟩,?_⟩
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have hh := ih (fun a ha => hf _ (by omega)) (fun a ha => hs _ (by omega))
    rcases hs n (by omega) with he|he
    · rwa [← he]
    exact .tail hh ⟨he,k,hf _ (by omega),hf _ le_rfl⟩

variable (hw : w ∈ domain (Edge X)) (hx : Supported ht e p.radius p.tags w x)
include hw hx

theorem letter_link (hi : i < x.length) {k : ℕ}
    (h : ∀ a, A (recording ht e p g x i a) k) :
    A.link X (g • position ht e i x) (g • position ht e (i+1) x) := by
  let f := fun a => g • slotVisit ht e p i a x
  have hf : A.link X (f 0) (f (p.radius+1)) := by
    refine steps_link (k := k) (fun a ha => h ⟨a,by omega⟩) ?_
    intro a ha
    dsimp [f]
    rw [visit_letter ht e hi, visit_letter ht e hi,← mul_smul,← mul_smul]
    exact (slot_step ht hw (hx x[i] (List.getElem_mem hi)) a).imp
      (congrArg ((g*frame ht e (x.take i)) • ·)) (automorphismGroup_invariant X _ _ _).mpr
  have he : f 0 = g • position ht e i x := by
    dsimp [f]
    rw [visit_letter ht e hi]
    rfl
  have he' : f (p.radius+1) = g • position ht e (i+1) x := by
    dsimp [f,slotVisit]
    rw [terminal_slot (p := p) hw (fun a ha => hx a (List.mem_of_mem_take ha))]
    rfl
  rwa [he,he'] at hf

theorem interval_link (hi : i < j) (hj : j ≤ x.length)
    (h : ∀ a, i ≤ a → a < j → ∃ k, ∀ b, A (recording ht e p g x a b) k) :
    A.link X (g • position ht e i x) (g • position ht e j x) := by
  induction j, hi using Nat.le_induction with
  | base =>
    obtain ⟨k,hk⟩ := h i le_rfl (Nat.lt_succ_self _)
    exact letter_link hw hx hj hk
  | succ j h₁ ih =>
    obtain ⟨k,hk⟩ := h j (by omega) (Nat.lt_succ_self _)
    exact (ih (by omega) (fun a ha ha' => h a ha (by omega))).trans (letter_link hw hx hj hk)

end LinearCycles.Pieces
end
