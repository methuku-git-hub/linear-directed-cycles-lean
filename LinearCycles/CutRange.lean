module

public import LinearCycles.CoreRange

/-! Every site charged by a cut record is close to its entry, including sites hit by any alternative interior of positive conditional mass. -/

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

def Constituent.touches (z : s.Constituent) (v : V) :=
  v ∈ z.stamps ∨ ∃ c, z.core = some c ∧ c.sites.site v ≠ 0

theorem Constituent.touches_price (z : s.Constituent) (hv : z.price D₂ v ≠ 0) :
    z.touches v := by
  by_cases he : v ∈ z.stamps
  · exact Or.inl he
  rw [price,ite_eq_right he,zero_add] at hv
  right
  cases z with
  | short => exact (hv rfl).elim
  | tail => exact (hv rfl).elim
  | exterior c _ =>
    refine ⟨c,rfl,?_⟩
    change c.sites.charge s.size D₂ v ≠ 0 at hv
    intro hh
    simp [Sites.Family.charge,hh] at hv

theorem Core.touches_near (c : s.Core) (j : s.lastCut c.idx)
    (hv : (Constituent.exterior c j).touches v) :
    ReachWithin (undirected X) s.radius c.entry v := by
  rcases hv with hm|⟨t,hc,ht'⟩
  · rcases (Constituent.exterior_mem c j v).mp hm with h|h
    · exact c.end_near h
    have hn := c.sites.mem_reserved.mp h
    exact c.site_near (ne_of_gt (lt_of_le_of_lt (by unfold Sites.reserveLevel; positivity) hn))
  have he : c = t := Option.some.inj hc
  exact c.site_near (he.symm ▸ ht')

variable (s)

theorem long_range (i : s.Length) (h : s.long (len i.val)) :
    (s.longStep i h).carries Constituent.touches s.radius := by
  apply Itinerary.carries_single
  intro a b z hz
  let c : s.Core := ⟨i,h,z.2.1,z.2.2⟩
  obtain ⟨he,hf⟩ := (s.family i).fixed_ends (s.fit i) hz c.canonical_mem
  refine ⟨?_,fun v hv => ?_⟩
  · rw [← he,← hf]
    exact cut_distance (s := s) _ _ c.canonical_pos
  rw [← he]
  exact c.touches_near z.1 hv

theorem short_range (i : s.Length) (h : ¬s.long (len i.val)) :
    (s.shortStep i h).carries Constituent.touches s.radius := by
  apply Itinerary.carries_single
  intro a b z hz
  obtain ⟨he,hf,hz'⟩ := whole_ends ht e s.p s.w _ _ hz
  rw [← he,← hf]
  refine ⟨cut_distance (s := s) _ _ hz',fun v hv => ?_⟩
  rcases hv with hv|⟨_,hc,_⟩
  · obtain ⟨v,hu,rfl⟩ := mem_image.mp hv
    exact stretch_distance (i := 0) (j := len i.val) s.valid (cut_supported (s := s) hz')
      (by rw [List.length_ofFn]; exact s.length_le i) s.size_two (z.2.2.1.val+1) z.2.1
      (by rw [List.length_ofFn]; exact (Nat.zero_add _).le) hu
  contradiction

end Selection

end LinearCycles.Pieces
end
