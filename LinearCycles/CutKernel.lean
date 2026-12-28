module

public import LinearCycles.FrameRecords
public import LinearCycles.CutContinuity

/-! Construct the invariant transition kernel of a weighted cut. The
random initial frame is independent of the weights. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Cuts
variable (P : Law T) (Y : T → ℕ → ℝ) (I : ℕ → T → V) (J : T → V) (l : ℕ) (d : ℝ)

def cutKernel (X : Digraph V) :=
  stationary X (joint P Y l d) (fun z => I z.1.val z.2) (fun z => J z.2)

theorem cut_st (ht : VertexTransitive X) :
    Stochastic X (cutKernel P Y I J l d X) := stationary_st ht _ _ _

theorem cut_identity [Nonempty V] (X : Digraph V) :
    AtCut (translated X P) (fun z => Y z.2) (fun i => located X (I i)) (located X J)
      l d (cutKernel P Y I J l d X) := by
  intro f
  have hz : Z (translated X P) (fun z => Y z.2) l d = Z P Y l d :=
    second_avg _ P (fun z => Cuts.mass (Y z) l d)
  rw [hz,cutKernel,stationary_records,translate_mean,← Law.scale]
  have he (g : Aut X) := joint_mean P Y l d (fun i z => f (g • I i z) (g • J z))
  simp only [located,he,Law.sum,evalTest,test,Nat.add_zero]
  exact sum_congr rfl fun i _ => (translate_mean X P
    (fun z => W (fun z : Aut X × T => Y z.2) l d i z *
      f (z.1 • I i z.2) (z.1 • J z.2))).symm

theorem cut_support {a b : V} (h : cutKernel P Y I J l d X a b ≠ 0) :
    ∃ (g : Aut X) (z : T) (i : ℕ), P.mass z ≠ 0 ∧ i ≤ l ∧ g • I i z = a ∧ g • J z = b := by
  obtain ⟨g,z,hz,h₁,h₂⟩ := stationary_support h
  exact ⟨g,z.2,z.1.val,joint_support P Y hz,Nat.le_of_lt_succ z.1.isLt,h₁,h₂⟩

theorem cut_at {B : Type} [TopologicalSpace B] {s : Set B} {w : B}
    {P : B → Law T} {Y : B → T → ℕ → ℝ} (hd : 0 < d)
    (hp : ∀ z, ContinuousWithinAt (fun q => (P q).mass z) s w)
    (hy : ∀ z, (P w).mass z ≠ 0 → ∀ i ≤ l, ContinuousWithinAt (fun q => Y q z i) s w)
    (X : Digraph V) (a b : V) :
    ContinuousWithinAt (fun q => cutKernel (P q) (Y q) I J l d X a b) s w :=
  stationary_at (joint_cont hd hp hy) X _ _ _ _

end LinearCycles.Pieces
end
