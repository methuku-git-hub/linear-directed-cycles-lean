module

public import LinearCycles.CutRange
public import LinearCycles.RecordedCosts

/-! All charged sites of a recorded turn lie within twelve times the common radius of its first endpoint. -/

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
variable {s} {v a b : V} {D₂ : ℕ}
open Cuts Extraction

variable (s)

theorem tail_range : s.drawTail.carries Constituent.touches s.radius := by
  apply Itinerary.carries_single
  intro a b z hz
  obtain ⟨he,hf,hz'⟩ := tail_ends ht e s.p s.w s.tail_pos hz
  have hs : Supported ht e s.p.radius s.p.tags s.w (List.ofFn z.2) :=
    raw_support (left_ne_zero_of_mul (div_ne_zero_iff.mp hz').1)
  have hn : (List.ofFn z.2).length ≤ s.size := by
    rw [List.length_ofFn]; exact (s.dimensions s.longest).tail.le
  rw [← he,← hf]
  have he' := position_zero ht e (List.ofFn z.2)
  refine ⟨?_,fun v hv => ?_⟩
  · have h' := word_distance s.valid hs hn 0 (List.ofFn z.2).length z.1
    rw [he',position_full] at h'
    exact h'.mono (by unfold radius; omega)
  rcases hv with hv|⟨_,hc,_⟩
  · obtain ⟨v,hu,rfl⟩ := mem_image.mp hv
    have h' := stretch_distance (i := 0) (j := s.tailSize) s.valid hs hn s.size_two 0 z.1
      (show 0+s.tailSize ≤ (List.ofFn z.2).length by simp) hu
    rw [he'] at h'
    exact h'
  contradiction

theorem cut_range (i : s.Length) : (s.drawCut i).carries Constituent.touches s.radius := by
  unfold drawCut
  split
  · exact s.long_range i _
  exact s.short_range i _

theorem turn_range : s.turn.carries Constituent.touches (12*s.size^4) := by
  have hh := Itinerary.carries_product s.drawTail s.chosen s.drawCut s.cut_range s.tail_range
  refine Itinerary.carries_mono _ (Itinerary.carries_passage _ hh) ?_
  have := s.longest.range
  unfold radius
  omega

variable {s} {F₀ : ℕ} (t : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)

theorem cost_range {z : s.turn.Ω} (hz : s.turn.paths.value a b z ≠ 0)
    (hv : (turnCosts t h).F z v ≠ 0) :
    ReachWithin (undirected X) (12*s.size^4) a v := by
  change s.turn.cost (fun y => y.price D₂ v) z ≠ 0 at hv
  rw [← Itinerary.entry_sum] at hv
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hv
  exact (s.turn_range a b z hz).2 _ (List.get_mem _ i) v (Constituent.touches_price _ hi)

end Selection

end LinearCycles.Pieces
end
