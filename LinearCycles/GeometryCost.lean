module

public import LinearCycles.SeparationRule

/-! Joint geometric charge with the order of the dependencies explicit.
Earlier split estimates suffice at every new length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real Geometry
variable {X : Digraph V} {e : V} {I : Type} [Fintype I] {K : Kernel V}
  {F Y : I → List A → V} {β α ε : ℝ} {G H : ℕ} {B : Finset ℕ} {tag : A → ℕ}

def geometryPrice (α : ℝ) (G J n : ℕ) : ℝ :=
  if G ≤ n then J * (4 * exp (-(α*n)/500)) else 0

structure Layout (D : Model A V) (X : Digraph V) (e : V) (α β : ℝ) (G : ℕ)
    (K : Kernel V) (F Y : I → List A → V) : Prop where
  frames : D.Framed X e
  last : ∀ i, D.LastSlot X e (Y i)
  first : ∀ i, ∀ x y : List A, 0 < x.length → F i (x++y) = F i x
  volume : ∀ v t, ((near K v t).card : ℝ) ≤ 2 * exp t
  beta : 0 < β
  small : β ≤ α/2000
  threshold : 6 ≤ G
  length : ∀ l, G ≤ 3*l → Long α l

theorem geometry_nonneg (α : ℝ) (G J n : ℕ) : 0 ≤ geometryPrice α G J n := by
  unfold geometryPrice; split <;> positivity

variable {D} (hl : D.Layout X e α β G K F Y)
include hl

theorem Layout.pointwise (x : List A) :
    strict D.test x * (1-gapTest K β G F Y x) ≤
      ∑ i, D.meets (fun z => near K (F i z) (2*β*x.length)) (Y i) x := by
  have hp (i : I) (_ : i ∈ univ) :
      0 ≤ D.meets (fun z => near K (F i z) (2*β*x.length)) (Y i) x := by
    rw [meets]; split
    · exact (strict_mem D.test_unit _).1
    exact le_rfl
  by_cases he : gapTest K β G F Y x = 1
  · rw [he,sub_self,mul_zero]; exact sum_nonneg hp
  obtain ⟨_,i,hi⟩ := gap_loss hl.beta (by linarith [hl.threshold]) he
  refine le_trans ?_ (single_le_sum hp (mem_univ i))
  rw [meets,ite_eq_left hi]
  exact mul_le_of_le_one_right (strict_mem D.test_unit _).1
    (sub_le_self _ (gap_unit _ _ _ _ _ _).1)

theorem Layout.cost (ht : VertexTransitive X) (hd : D.TagData α H B tag)
    (hb : D.Before ε n) (he : ε ≤ 1/2) (hk : 0 < k) (hk' : k < n) :
    avg D.law n (fun x => strict D.test x * (1-gapTest K β G F Y x)) ≤
      geometryPrice α G (Fintype.card I) n * D.sigma k * D.sigma (n-k) := by
  unfold geometryPrice
  split
  next hg =>
    let S (i : I) (z : List A) := near K (F i z) (2*β*n)
    have hu (i : I) : avg D.law n (D.meets (S i) (Y i)) ≤
        4 * exp (-(α*n)/500) * D.sigma k * D.sigma (n-k) :=
      geometric_pair hl.frames ht hd hl.small (hl.threshold.trans hg)
        (fun l h => hl.length l (hg.trans h)) hb he hk hk' (hl.last i) (S i)
        (fun x y hx => by unfold S; rw [hl.first i x y hx]) (fun _ => hl.volume _ _)
    calc
      _ ≤ avg D.law n (fun x => ∑ i, D.meets (S i) (Y i) x) := by
        apply avg_mono
        intro x hx
        exact (hl.pointwise x).trans_eq (by rw [hx])
      _ ≤ _ := by
        rw [avg_sum D.law n univ (fun i => D.meets (S i) (Y i))]
        have hh := sum_le_sum (s := univ) (fun i _ => hu i)
        rw [sum_const,card_univ,nsmul_eq_mul] at hh
        exact hh.trans_eq (by ring)
  next hg =>
    rw [zero_mul,zero_mul,← avg_const D.law n 0]
    apply avg_mono
    intro x hx
    simp [gapTest,hx,hg]

end LinearCycles.Intervals.Model
end
