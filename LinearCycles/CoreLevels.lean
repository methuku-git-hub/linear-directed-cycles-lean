module

public import LinearCycles.PackedVisit

/-! The middle constituent uses the chosen word, with levels determined by its slot index. Endpoints agree with the sampled record throughout the class. -/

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
open Sites
variable {D₂ : ℕ}
namespace Core
variable (b : s.Core) {o : b.words} {a : Place s.p}

def retainedLevels (j : s.lastCut b.idx) (o : b.words) : Levels V := fun v k =>
  ∃ a : Place s.p, o.1.val+1 ≤ a.1 ∧ a.1 < b.R-j.val ∧
    coreMap ht e b.frame o a = v ∧ b.level o a.1 = k

theorem retained_link (j : s.lastCut b.idx) (ho : b.sites.law.mass o ≠ 0) :
    (b.retainedLevels j o).link X b.entry (b.exit j) := by
  obtain ⟨hm,hz⟩ := b.supported ho
  have hu := cut_supported (s := s) (i := b.idx) (mem_filter.mp hz).2.ne'
  obtain ⟨hl,hr⟩ := (s.family b.idx).endpoints (s.fit b.idx) j b.key hm
  change leftEnd ht e b.canonical = leftEnd ht e o at hl
  change rightEnd ht e j b.canonical = rightEnd ht e j o at hr
  rw [entry,exit,hl,hr]
  have hh : o.1.val+1 < b.R-j.val :=
    ((s.live b.idx).long_cut (s.dimensions (s.live b.idx)).short j (Nat.le_of_lt_succ o.1.isLt)).1
  exact interval_link s.valid hu hh (by rw [List.length_ofFn]; exact Nat.sub_le _ _)
    (fun n hn h' => ⟨b.level o n,fun k => ⟨(n,k),hn,h',rfl,rfl⟩⟩)

theorem retained_repeat {j : s.lastCut b.idx} (ho : b.sites.law.mass o ≠ 0)
    {k k' : ℕ} (hk : b.retainedLevels j o v k) (hk' : b.retainedLevels j o v k') :
    k' ≤ k + s.p.cutoff := by
  obtain ⟨a,_,_,ha,rfl⟩ := hk
  obtain ⟨a',_,hr,hb,rfl⟩ := hk'
  exact b.level_span o (b.geometry_repeat (a := a) (a' := a') ho
    (hr.trans_le (Nat.sub_le _ _)) (ha.trans hb.symm))

end Core
end Selection

end LinearCycles.Pieces
end
