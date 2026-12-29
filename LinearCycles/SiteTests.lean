module

public import LinearCycles.GoodProposals
public import LinearCycles.Correction

/-! Site tests and pair tests retain the original list identity, including the family name and the outcome. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

abbrev Item {I : Type} (Ω : I → Type) := Sigma Ω

def Lists.foot (D : Lists I V Ω) (q : Item Ω) := D.sites q.1 q.2
def State.item (s : State I V Ω) (q : Item Ω) := s.weight q.1 q.2

structure Scheme (V : Type) where
  metric : Gauge V
  base : ℕ
  height : ℕ
  width : ℕ
  levels : Finset ℕ
  large : 16 ≤ base
  above : ∀ h ∈ levels, base < h
  below : ∀ h ∈ levels, h ≤ height

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}

def horizon (S : Scheme V) : ℝ := S.width * (S.height:ℝ)
def gap (S : Scheme V) (a : V × V) := S.metric.dist a.1 a.2
def scale (S : Scheme V) (a : V × V) := exp (-(4*S.gap a))
def radius (S : Scheme V) (a : V × V) :=
  if a.1 = a.2 then S.base else 8 * ⌈S.gap a⌉₊

def valid (S : Scheme V) (a : V × V) :=
  a.1 = a.2 ∨ (S.base:ℝ) < S.gap a ∧ S.gap a ≤ S.horizon

def rooted (D : Lists I V Ω) (a : V × V) (q : Item Ω) :=
  D.strong q.1 a.1 ∧ a.1 ∈ D.foot q ∧ a.2 ∈ D.foot q

def member (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :=
  S.valid a ∧ rooted D a q

def tests (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) :=
  (D.foot q ×ˢ D.foot q).filter fun a => S.valid a ∧ D.strong q.1 a.1

def rows (S : Scheme V) (D : Lists I V Ω) (a : V × V) :=
  univ.filter (S.member D a)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem mem_tests : a ∈ S.tests D q ↔ S.member D a q := by
  simp only [tests,mem_filter,mem_product,member,rooted]
  tauto

omit [DecidableEq I] in
theorem mem_rows : q ∈ S.rows D a ↔ S.member D a q := by simp [rows]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem count (hs : D.Short N) (S : Scheme V) (q : Item Ω) :
    ((S.tests D q).card:ℝ) ≤ (N:ℝ)^4 := by
  refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
  rw [card_product,Nat.cast_mul]
  exact (mul_self_le_mul_self (Nat.cast_nonneg _) (hs.length q.1 q.2)).trans_eq (by ring)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem site (S : Scheme V) (v : V) : S.valid (v,v) := .inl rfl

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem self_gap (S : Scheme V) (v : V) : S.gap (v,v) = 0 := S.metric.self v

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem pair (ha : (S.base:ℝ) < S.gap a) : a.1 ≠ a.2 := by
  intro h
  rw [gap,h,S.metric.self] at ha
  exact (not_lt_of_ge (Nat.cast_nonneg _)) ha

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem pair_range (ha : (S.base:ℝ) < S.gap a) :
    8 * S.gap a ≤ (S.radius a:ℝ) ∧ (S.radius a:ℝ) ≤ 8 * (S.gap a+1) := by
  rw [radius,ite_eq_right (pair ha)]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num),
    mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (S.metric.nn _ _)).le (by norm_num)⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem radius_bounds (ha : S.valid a) :
    S.base ≤ S.radius a ∧ 8 * S.gap a ≤ (S.radius a:ℝ) := by
  rcases ha with he | ⟨hh,_⟩
  · simp [radius,gap,he,S.metric.self]
  have hl := (pair_range hh).1
  refine ⟨Nat.cast_le (α := ℝ) |>.mp ?_,hl⟩
  linarith only [hl,hh,Nat.cast_nonneg (α := ℝ) S.base]

end Scheme

end LinearCycles.ListChoice
end
