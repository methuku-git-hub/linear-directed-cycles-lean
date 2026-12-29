module

public import LinearCycles.ReturnFrequency

/-! Identify the entry and exit slots in every supported representative of an exterior class. -/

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

namespace Core
variable (b : s.Core) (j : s.lastCut b.idx) {o : b.words}

def exit := b.frame • rightEnd ht e j b.canonical

def entryPlace (o : b.words) : Place s.p := (o.1.val+1,⟨0,by omega⟩)
def exitPlace : Place s.p := (b.R-j.val-1,⟨s.p.radius+1,by omega⟩)

theorem cuts_fit : (cutWindow B b.R).left + (cutWindow B b.R).right + 4 ≤ b.R :=
  (s.dimensions (s.live b.idx)).smooth.fits

theorem entry_lt (o : b.words) : o.1.val+1 < b.R := by
  have := b.cuts_fit
  have : o.1.val < (cutWindow B b.R).left + 1 := o.1.isLt
  omega

theorem exit_lt : 1 < b.R - j.val := by
  have := b.cuts_fit
  have : j.val < (cutWindow B b.R).right + 1 := j.isLt
  omega

theorem entry_at (ho : b.sites.law.mass o ≠ 0) :
    coreMap ht e b.frame o (b.entryPlace o) = b.entry := by
  have he := ((s.family b.idx).endpoints (s.fit b.idx) (⟨0,by omega⟩) b.key (b.supported ho).1).1
  change leftEnd ht e b.canonical = leftEnd ht e o at he
  rw [entry,he]
  change b.frame • slotVisit ht e s.p (o.1.val+1) 0 (List.ofFn o.2) = _
  rw [visit_letter ht e (by rw [List.length_ofFn]; exact b.entry_lt o)]
  rfl

theorem exit_at (ho : b.sites.law.mass o ≠ 0) :
    coreMap ht e b.frame o (b.exitPlace j) = b.exit j := by
  have he := ((s.family b.idx).endpoints (s.fit b.idx) j b.key (b.supported ho).1).2
  change rightEnd ht e j b.canonical = rightEnd ht e j o at he
  have hu := cut_supported (s := s) (i := b.idx) (mem_filter.mp (b.supported ho).2).2.ne'
  have hn := b.exit_lt j
  rw [exit,he]
  change b.frame • slotVisit ht e s.p (b.R-j.val-1) (s.p.radius+1) (List.ofFn o.2) = _
  rw [slotVisit,Nat.sub_add_cancel (by omega : 1 ≤ b.R-j.val),
    terminal_slot (p := s.p) s.valid (fun a ha => hu a (List.mem_of_mem_take ha))]
  rfl

theorem entry_hit (ho : b.sites.law.mass o ≠ 0) : b.wholeHit b.entry o = 1 := by
  refine ite_eq_left ⟨b.entryPlace o,mem_product.mpr ⟨mem_Ico.mpr ?_,mem_univ _⟩,b.entry_at ho⟩
  exact ⟨Nat.succ_pos _,b.entry_lt _⟩

theorem exit_hit (ho : b.sites.law.mass o ≠ 0) : b.wholeHit (b.exit j) o = 1 := by
  refine ite_eq_left ⟨b.exitPlace j,mem_product.mpr ⟨mem_Ico.mpr ?_,mem_univ _⟩,b.exit_at j ho⟩
  change 1 ≤ b.R-j.val-1 ∧ b.R-j.val-1 < b.R-0
  have := b.exit_lt j
  omega

theorem endpoints_common :
    b.common b.entry (b.exit j) = 1 ∧
      (∀ v, b.common b.entry v = b.frequency v) ∧ (∀ v, b.common v (b.exit j) = b.frequency v) := by
  refine ⟨?_,?_,?_⟩
  · refine Eq.trans ?_ (b.sites.law.mean_const 1)
    exact b.sites.law.congr fun o ho => by rw [b.entry_hit ho,b.exit_hit j ho,one_mul]
  · exact fun v => b.sites.law.congr fun o ho => by rw [b.entry_hit ho,one_mul]
  · exact fun v => b.sites.law.congr fun o ho => by rw [b.exit_hit j ho,mul_one]

end Core
end Selection

end LinearCycles.Pieces
end
