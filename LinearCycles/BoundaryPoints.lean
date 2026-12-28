module

public import LinearCycles.Parts

/-! Each positive crossing has its tail close to a mixed vertex or
an exceptional center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}
open Kernel
variable {Z S P : Finset V} {W : Kernel V} {B : ℝ} {z : V → ℝ}

def exception (Z S : Finset V) (W : Kernel V) (B : ℝ) (i : V) :=
  i ∈ Z ∧ B/1000 ≤ ∑ j ∈ Z, crossing S W i j

def special (Z S : Finset V) (W : Kernel V) (B : ℝ) (z : V → ℝ) :=
  univ.filter fun i => middle (z i) ∨ exception Z S W B i

structure Smooth (X : Digraph V) (Z S : Finset V) (W : Kernel V) (B : ℝ) (z : V → ℝ) :
    Prop where
  slow : Slow X z
  unit : ∀ v, 0 ≤ z v ∧ z v ≤ 1
  ordinary : ∀ i ∈ Z, ¬exception Z S W B i → |bit S i - z i| ≤ 1/20

omit [Fintype V] in
theorem near_bit (hz : Slow X z) (hu : ∀ v, 0 ≤ z v ∧ z v ≤ 1)
    {i j : V} (hi : |bit S i - z i| ≤ 1/20)
    (hd : ReachWithin (undirected X) r i j)
    (hm : ∀ v, ReachWithin (undirected X) r i v → ¬ middle (z v)) :
    |bit S i - z j| ≤ 1/10 := by
  refine walk_prop hd (fun a => |bit S i - z a| ≤ 1/10) (by linarith) ?_
  intro a b hb he h
  have h₁ := abs_le.mp (hz a b he)
  have h₂ := abs_le.mp h
  have hx : z b < 1/10 ∨ 9/10 < z b :=
    or_iff_not_imp_left.mpr fun e => lt_of_not_ge fun hh => hm b hb ⟨le_of_not_gt e,hh⟩
  rw [abs_le]
  unfold bit at h₂ ⊢
  split_ifs at h₂ ⊢ <;> rcases hx with h|h <;> constructor <;> linarith [hu b]

theorem crossing_near (hz : Smooth X Z S W B z) (hg : Span X (6*r) W)
    {i j : V} (hi : i ∈ Z) (hj : j ∈ Z) (hw : W i j ≠ 0) (hc : ¬(i ∈ S ↔ j ∈ S)) :
    Near X (6*r) (special Z S W B z) i := by
  by_contra hn
  have absent (v : V) (hv : ReachWithin (undirected X) (6*r) i v) :
      ¬middle (z v) ∧ ¬exception Z S W B v := by
    exact not_or.mp fun h => hn ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,reverse_underlying hv⟩
  have hd := hg.under i j hw
  have h₁ := near_bit hz.slow hz.unit (hz.ordinary _ hi (absent i (.refl _ _)).2)
    hd (fun v hv => (absent v hv).1)
  have h₂ := hz.ordinary j hj (absent j hd).2
  unfold bit at h₁ h₂
  rw [abs_le] at h₁ h₂
  by_cases h : i ∈ S
  · have h' : j ∉ S := fun hj => hc (iff_of_true h hj)
    rw [ite_eq_left h] at h₁
    rw [ite_eq_right h'] at h₂
    linarith
  have h' : j ∈ S := by by_contra hj; exact hc (iff_of_false h hj)
  rw [ite_eq_right h] at h₁
  rw [ite_eq_left h'] at h₂
  linarith

def fragment (X : Digraph V) (r : ℕ) (S P : Finset V) (i j : V) :=
  Near X (8*r) P i ∧ ¬(i ∈ S ↔ j ∈ S)

theorem pays : PaidBy X r S Z W (Near X r P) (fragment X r S P) := by
  intro a ha i _ j _ hc hi _ _
  exact ⟨ha.chain (mem_around.mp hi) (by omega),hc⟩

end LinearCycles.Region
end
