module

public import LinearCycles.ReturnEnds
public import LinearCycles.DrawSetup

/-! Distances for testing a return. The same threshold applies to both turns and to every retained length. -/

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

def returnSlope (α : ℝ) (C : ℕ) := spreadRate α C * (α/4000/10000)
def returnFactor (α : ℝ) (C N : ℕ) := exp (-(returnSlope α C * N))

theorem returnSlope_pos (ha : 0 < α) (C : ℕ) : 0 < returnSlope α C :=
  mul_pos (spreadRate_pos ha C) (by positivity)

def separation (s : Selection ht e α ε C B u) := s.p.beta * (s.size:ℝ) / 10000
def far (s : Selection ht e α ε C B u) (x y : V) :=
  best (walkMetric ht e s.p s.w) x y ≤ exp (-s.separation)

theorem separation_nn (s : Selection ht e α ε C B u) : 0 ≤ s.separation := by
  have := s.longest.plan.bounds.beta
  unfold separation
  positivity

theorem decay_eq (s : Selection ht e α ε C B u) :
    exp (-(spreadRate α C * s.separation)) = returnFactor α C s.size := by
  unfold separation returnFactor returnSlope
  rw [s.longest.plan.beta]
  ring_nf

def fixedHit (v : V) (z : s.Constituent) : ℝ := if v ∈ z.stamps then 1 else 0

theorem fixedHit_nn (v : V) (z : s.Constituent) : 0 ≤ fixedHit v z := by
  unfold fixedHit
  split <;> norm_num

def census (s : Selection ht e α ε C B u) (v : V) : s.Constituent → Counts
  | .exterior b j => Returns.probe s.far b.entry (b.exit j) v (b.frequency v) (b.frequency_nn v)
  | .short i h z => brief _ (fixedHit_nn v (.short i h z))
  | .tail z => brief _ (fixedHit_nn v (.tail z))

variable (hN : spreadConstant u (u^60) C α ≤ s.size)
include hN

theorem frequency_estimate (v : V) (i : s.Length) (h : s.long (len i.val)) :
    s.average (fun b => b.frequency v) i h ≤ (s.size:ℝ)^2 :=
  (average_frequency v i h).trans ((mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg s.size)).trans_eq
    (sq _).symm)

theorem common_estimate (hd : s.far v v') (i : s.Length) (h : s.long (len i.val)) :
    s.average (fun b => b.common v v') i h ≤ (s.size:ℝ)^2 * returnFactor α C s.size := by
  refine (average_common s.separation_nn hd i h).trans ?_
  rw [factor,s.decay_eq,mul_right_comm,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _))
    (exp_pos _).le

theorem long_census (v : V) (i : s.Length) (h : s.long (len i.val)) :
    Limited (s.longStep i h) (s.census v) ((s.size:ℝ)^2) (returnFactor α C s.size) := by
  let P := (s.family i).paths (s.fit i)
  let core := fun z : CoreFamily.Record X (cutWindow B (len i.val)) (s.classes i) =>
    (⟨i,h,z.2.1,z.2.2⟩ : s.Core)
  refine single_bound P (fun z => .exterior (core z) z.1) (s.census v) ?_
  refine probe_bound (M := (s.size:ℝ)^2) (δ := returnFactor α C s.size) P s.far (fun z => (core z).entry) (fun z => (core z).exit z.1)
    (fun x z => (core z).frequency x) (fun x y z => (core z).common x y)
    (fun _ _ => Core.frequency_nn _ _) (fun _ _ _ => Core.common_nn _ _ _) ?_ ?_ ?_
    (mul_nonneg (sq_nonneg _) (exp_pos _).le) v
  · intro x y z hz
    have he : (core z).entry = x ∧ (core z).exit z.1 = y :=
      (s.family i).fixed_ends (s.fit i) hz (core z).canonical_mem
    refine ⟨he.1,he.2,?_⟩
    rw [← he.1,← he.2]
    exact (core z).endpoints_common z.1
  · intro x
    exact ((s.family i).paths_bill (s.fit i) (fun g z => Core.frequency ⟨i,h,g,z⟩ x)).trans_le
      (frequency_estimate hN x i h)
  · intro x y hd
    exact ((s.family i).paths_bill (s.fit i) (fun g z => Core.common ⟨i,h,g,z⟩ x y)).trans_le
      (common_estimate hN hd i h)

end Selection

end LinearCycles.Pieces
end
