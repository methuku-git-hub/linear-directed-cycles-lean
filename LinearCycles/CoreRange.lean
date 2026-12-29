module

public import LinearCycles.StretchRange
public import LinearCycles.PartStamps
public import LinearCycles.TurnRecords

/-! All supported visits of a conditional core and its fixed exterior lie near the same cut boundary, even when different words witness different sites. -/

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

def radius (s : Selection ht e α ε C B u) := 2*walkRange s.p s.size

theorem size_two (s : Selection ht e α ε C B u) : 2 ≤ s.size := by
  have := s.longest.scale.2
  omega

theorem cut_supported {i : s.Length} {o : s.cutWord i}
    (ho : (cutLaw ht e s.p (len i.val) (cutWindow B (len i.val)) s.w).mass o ≠ 0) :
    Supported ht e s.p.radius s.p.tags s.w (List.ofFn o.2) :=
  raw_support (((model ht e s.p s.w).terminal_raw (s.live i).pos (s.live i).removed
    (Cuts.joint_support _ _ ho)).1)

theorem cut_distance {i : s.Length} {o : s.cutWord i} (g : Aut X) (j : s.lastCut i)
    (ho : (cutLaw ht e s.p (len i.val) (cutWindow B (len i.val)) s.w).mass o ≠ 0) :
    ReachWithin (undirected X) s.radius (g • leftEnd ht e o) (g • rightEnd ht e j o) :=
  (word_distance s.valid (cut_supported (s := s) ho)
    (show (List.ofFn o.2).length ≤ s.size by rw [List.length_ofFn]; exact s.length_le _)
    (o.1.val+1) (len i.val-j.val) g).mono (by unfold radius; omega)

namespace Core
variable (c : s.Core)

def entry := c.frame • leftEnd ht e c.canonical

theorem canonical_mem : c.canonical ∈ c.key.val.2 :=
  ((s.family c.idx).inhabited c.key).choose_spec

theorem canonical_pos :
    (cutLaw ht e s.p c.R (cutWindow B c.R) s.w).mass c.canonical ≠ 0 :=
  (mem_filter.mp (((s.family c.idx).data _ c.key.property).1 c.canonical_mem)).2.ne'

theorem end_near (hv : c.frame⁻¹ • v ∈ c.ends) :
    ReachWithin (undirected X) s.radius c.entry v := by
  have hh := cut_supported (s := s) c.canonical_pos
  have hn : (List.ofFn c.canonical.2).length ≤ s.size := by
    rw [List.length_ofFn]; exact s.length_le _
  have hu {i j : ℕ} := stretch_distance (i := i) (j := j) s.valid hh hn s.size_two (c.canonical.1.val+1) c.frame
  have hr : c.left+c.right < c.R := c.bounds.2.2.1
  rw [← smul_inv_smul c.frame v]
  rcases mem_union.mp hv with h|h
  · exact hu (by rw [List.length_ofFn]; change 0+c.left ≤ c.R; omega) h
  exact hu (by rw [List.length_ofFn]; change c.R-c.right+c.right ≤ c.R; omega) h

theorem visit_near {o : c.words} (ho : c.sites.law.mass o ≠ 0)
    {i : Place s.p} (hi : i ∈ c.sites.slots) :
    ReachWithin (undirected X) s.radius c.entry (c.sites.visit o i) := by
  obtain ⟨ha,hb⟩ := c.supported ho
  have hu := cut_supported (s := s) (i := c.idx) (mem_filter.mp hb).2.ne'
  have hr : i.1 < c.R-c.right := (mem_Ico.mp (mem_product.mp hi).1).2
  have hl := ((s.family c.idx).endpoints (s.fit c.idx) (⟨0,by omega⟩) c.key ha).1
  change leftEnd ht e c.canonical = leftEnd ht e o at hl
  rw [entry,hl]
  exact word_slot s.valid hu (by rw [List.length_ofFn]; exact s.length_le _) s.size_two
    (o.1.val+1) (by rw [List.length_ofFn]; exact hr.trans_le (Nat.sub_le _ _)) i.2.isLt c.frame

theorem site_near (hv : c.sites.site v ≠ 0) : ReachWithin (undirected X) s.radius c.entry v := by
  obtain ⟨o,_,ho⟩ := exists_ne_zero_of_sum_ne_zero hv
  have hh := right_ne_zero_of_mul ho
  simp only [throughSite] at hh
  split at hh
  next h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact c.visit_near (left_ne_zero_of_mul ho) hi
  contradiction

end Core
end Selection

end LinearCycles.Pieces
end
