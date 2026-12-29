module

public import LinearCycles.RecordedRun

/-! Short cuts and tails need only the fixed vertices. Any level containing their stamps can carry the full directed segment. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
variable {s} {v v' : V}
open Guards Cuts Extraction Encounters Sampling.Returns

variable {x y : V} {A : Levels V} {k : ℕ} {z : s.Constituent}

theorem plain_link (hn : z.core = none) (h : segment z x y)
    (hp : ∀ v ∈ z.stamps, A v k) : A.link X x y := by
  cases z with
  | exterior => contradiction
  | short i hl z =>
    obtain ⟨hx,hy,hw⟩ := whole_ends ht e s.p s.w (len i.val) (cutWindow B (len i.val)) h
    rw [← hx,← hy]
    have hu := cut_supported (s := s) (i := i) hw
    have hh : z.2.2.1.val+1 < len i.val-z.1.val :=
      ((s.live i).long_cut (s.dimensions (s.live i)).short z.1
        (Nat.le_of_lt_succ z.2.2.1.isLt)).1
    refine interval_link s.valid hu hh (by rw [List.length_ofFn]; exact Nat.sub_le _ _) ?_
    intro n _ hn
    exact ⟨k,fun a => hp _ (mem_image.mpr ⟨_,stretch_slot (Nat.zero_le n) (by omega) a,rfl⟩)⟩
  | tail z =>
    obtain ⟨hx,hy,hw⟩ := tail_ends ht e s.p s.w s.tail_pos h
    have hu : Supported ht e s.p.radius s.p.tags s.w (List.ofFn z.2) :=
      raw_support (left_ne_zero_of_mul (div_ne_zero_iff.mp hw).1)
    have h₀ : z.1 • position ht e 0 (List.ofFn z.2) = x := by rw [position_zero,hx]
    have h₁ : z.1 • position ht e (List.ofFn z.2).length (List.ofFn z.2) = y := by
      rw [position_full]
      exact hy
    rw [← h₀,← h₁]
    have hh : 0 < (List.ofFn z.2).length := by
      rw [List.length_ofFn]
      exact Nat.succ_pos _
    refine interval_link s.valid hu hh le_rfl ?_
    intro n _ hn
    rw [List.length_ofFn] at hn
    exact ⟨k,fun a => hp _ (mem_image.mpr ⟨_,stretch_slot (Nat.zero_le n) (by omega) a,rfl⟩)⟩

theorem plain_payment (hn : z.core = none) (hv : v ∈ z.stamps) :
    1 ≤ (s.census v z).seen := by
  cases z with
  | exterior => contradiction
  | short | tail => simp only [census,brief,fixedHit,ite_eq_left hv,le_refl]

end Selection

end LinearCycles.Pieces
end
