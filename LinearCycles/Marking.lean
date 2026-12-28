module

public import LinearCycles.Readout

/-! Simultaneous estimation for cut records. A vertex is marked by
thresholding the first statistic, using only the stored draws. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]
variable [DecidableEq V] {t : ℝ} (S : V → Slot V t)

def hasMark (L : ℝ) (w : V → V → ℝ) (x : V → Draw V) (v : V) :=
  L/2 ≤ obs (xTest w v) x

def estimate (w : V → V → ℝ) (u : V → V → V → ℝ) (d : V → Prop) (x : V → Draw V)
    (v : V) := obs (yTest d w u v) x / obs (xTest w v) x

theorem marking (I N M : V → Finset V)
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (I i) (I j))
    (hm : ∀ a i, i ∉ M a → a ∉ I i)
    {L : ℝ} (hL : 0 < L)
    (h₁ : tail L ≤ 1/4)
    (h₂ : ∀ i, (N i).card * tail L ≤ 1/4) (h₃ : ∀ a, (M a).card * tail L ≤ 1/4)
    (w : V → V → ℝ) (u : V → V → V → ℝ) (z : V → ℝ) (P : Finset V)
    (hz : ∀ v, 0 ≤ z v ∧ z v ≤ 1)
    (hs : ∀ v a, a ∉ I v → w v a = 0 ∧ ∀ j, u v a j = 0)
    (hb : ∀ v a, Contribution (S a) (w v a) (u v a) (z v))
    (hup : ∀ v, t * (∑ a, (S a).B * w v a) ≤ L)
    (hlo : ∀ v ∈ P, 99/100 * L ≤ t * ∑ a, (S a).B * w v a) :
    ∃ x : V → Draw V, (∀ a, (S a).law.mass (x a) ≠ 0) ∧
      (∀ v ∈ P, hasMark L w x v) ∧
      (∀ v, hasMark L w x v →
        |estimate w u (fun a => (S a).bit) x v - z v| ≤ 1/20) ∧
      (∑ a, present (x a)) ≤ 2*t*∑ a, (S a).B := by
  let f := xTest w
  let g := yTest (fun a => (S a).bit) w u
  let c := fun v a => price (w v a) (u v a)
  have hs' (v a) (ha : a ∉ I v) (x) : f v a x = 0 ∧ g v a x = 0 := by
    obtain ⟨hw,hu⟩ := hs v a ha
    rcases x with _|(_|j) <;> simp [f,g,xTest,yTest,Y,W,U,hw,hu]
  have hv (v) : avg S (c v) ≤ 2 * L := by
    refine le_trans (b := ∑ a, 2*t*((S a).B*w v a))
      (sum_le_sum fun a _ => (hb v a).average) ?_
    rw [← Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hup v) (by norm_num)
  obtain ⟨x,hx,he,hc⟩ := choose_draws S I N M hn hm hL h₁ h₂ h₃ f g c hs'
    (fun v a => (hb v a).bound) hv
  refine ⟨x,hx,?_,?_,hc⟩
  · intro v hv'
    have hh : 99/100 * L ≤ avg S (f v) := by rw [avg_W]; exact hlo v hv'
    change L/2 ≤ obs (f v) x
    linarith [(abs_le.mp (he v).1).1]
  intro v hv'
  exact readout hL (hz v) (he v).1 (he v).2 ((avg_W S w v).trans_le (hup v))
    (avg_error S w u v (hb v)) hv'

omit [DecidableEq V] in
theorem location {L : ℝ} (hL : 0 < L) (w : V → V → ℝ) (x : V → Draw V)
    (v : V) (h : hasMark L w x v) : ∃ a, w v a ≠ 0 ∧ x a ≠ none := by
  by_contra! hn
  have he : obs (xTest w v) x = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases hh : w v a = 0
    · simp [xTest,W,hh]
    simp [xTest,W,hn a hh,present]
  unfold hasMark at h
  linarith

end LinearCycles.Record
end
