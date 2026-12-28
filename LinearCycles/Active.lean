module

public import LinearCycles.Sampled
public import LinearCycles.Incident

/-! Translating the two surviving color classes to a single type of
arcs, with the first color mandatory. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
open Allocation
variable {W : Kernel V} {B p τ : ℝ} {R : Bool → Finset (Arc V)}
  (s : Sampled Z W B p R)

def unionArcs (R : Bool → Finset (Arc V)) := R false ∪ R true
abbrev Active (R : Bool → Finset (Arc V)) := ↥(unionArcs R)

def start (e : Active R) := e.val.1
def finish (e : Active R) := e.val.2
def must (e : Active R) := e.val ∈ R false

omit [Fintype V] in
theorem mandatory_card (R : Bool → Finset (Arc V)) :
    (univ.filter (must (R := R))).card = (R false).card := by
  refine card_bij (fun e _ => e.val) (fun e h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  exact fun e he => ⟨⟨e,mem_union_left _ he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

include s
omit [Fintype V] in
theorem active_mem (e : Active R) : e.val ∈ arcs Z W :=
  (mem_union.mp e.property).elim (fun h => s.inside false h) (fun h => s.inside true h)

omit [Fintype V] in
theorem active_start (e : Active R) : start e ∈ Z := ((mem_arcs _).mp (active_mem s e)).1.1

omit [Fintype V] in
theorem active_finish (e : Active R) : finish e ∈ Z := ((mem_arcs _).mp (active_mem s e)).1.2

omit [Fintype V] in
theorem active_count (H : V → V → Prop) :
    (univ.filter fun e : Active R => H (start e) (finish e)).card =
      countIn (R false) (line Z W H) + countIn (R true) (line Z W H) := by
  have hd : Disjoint (line Z W H ∩ R false) (line Z W H ∩ R true) :=
    s.separate.mono inter_subset_right inter_subset_right
  rw [countIn,countIn,← card_union_of_disjoint hd,← inter_union_distrib_left]
  refine card_bij (fun e _ => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · exact fun e he => mem_inter.mpr
      ⟨(mem_line H _).mpr ⟨active_mem s e,(mem_filter.mp he).2⟩,e.property⟩
  intro e he
  obtain ⟨h,h'⟩ := mem_inter.mp he
  exact ⟨⟨e,h'⟩,mem_filter.mpr ⟨mem_univ _,((mem_line H _).mp h).2⟩,rfl⟩

omit [Fintype V] in
theorem must_count (H : V → V → Prop) :
    (univ.filter fun e : Active R => H (start e) (finish e) ∧ must e).card =
      countIn (R false) (line Z W H) := by
  refine card_bij (fun e _ => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro e he
    obtain ⟨h,h'⟩ := (mem_filter.mp he).2
    exact mem_inter.mpr ⟨(mem_line H _).mpr ⟨active_mem s e,h⟩,h'⟩
  intro e he
  obtain ⟨h,h'⟩ := mem_inter.mp he
  exact ⟨⟨e,mem_union_left _ h'⟩,mem_filter.mpr ⟨mem_univ _,((mem_line H _).mp h).2,h'⟩,rfl⟩

omit [Fintype V] in
theorem enough {v : V} (hv : v ∈ Z) :
    9/10*(p*B) ≤ ((univ.filter fun e : Active R => start e = v ∧ must e).card : ℝ) ∧
    ((Tour.exits (start (R := R)) v).card : ℝ) ≤ 22/10 * (p*B) := by
  have hm : (univ.filter fun e : Active R => start e = v ∧ must e).card =
      countIn (R false) (node Z W v true) := by
    simpa [node] using (must_count s (fun i _ => i = v))
  have he : (Tour.exits (start (R := R)) v).card =
      countIn (R false) (node Z W v true) + countIn (R true) (node Z W v true) := by
    simpa [node,Tour.exits] using (active_count s (fun i _ => i = v))
  rw [hm,he,Nat.cast_add]
  exact ⟨(s.node_count v hv true false).1,by
    linarith [(s.node_count v hv true false).2,(s.node_count v hv true true).2]⟩

end LinearCycles.Tests
end
