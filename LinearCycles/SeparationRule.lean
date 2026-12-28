module

public import LinearCycles.GeometricPair
public import LinearCycles.SlotWeights

/-! A continuous geometric restriction. Multiply the cutoffs for the slot
pairs. The rule vanishes at a close pair and equals one when all pairs are far. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

open Restriction Real Geometry
variable {A V I : Type} [Fintype I] {K : Kernel V} {β : ℝ} {G : ℕ} {x : List A}
    {F Y : I → List A → V}

def gapTest (K : Kernel V) (β : ℝ) (G : ℕ) (F Y : I → List A → V) (x : List A) :=
  if G ≤ x.length then
    ∏ i, screen (β*x.length) (2*β*x.length) (best K (F i x) (Y i x))
  else 1

theorem gap_unit (K : Kernel V) (β : ℝ) (G : ℕ) (F Y : I → List A → V) (x : List A) :
    0 ≤ gapTest K β G F Y x ∧ gapTest K β G F Y x ≤ 1 := by
  unfold gapTest
  split
  · exact ⟨prod_nonneg fun _ _ => (screen_mem _ _ _).1,
      prod_le_one₀ (fun _ _ => (screen_mem _ _ _).1) (fun _ _ => (screen_mem _ _ _).2)⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem gap_positive (hβ : 0 < β) (hG : 0 < G)
    (h : gapTest K β G F Y x ≠ 0) (hx : G ≤ x.length) (i : I) :
    best K (F i x) (Y i x) < exp (-(β*x.length)) := by
  have he : β*x.length < 2*β*x.length := by
    have hp : 0 < (x.length:ℝ) := by exact_mod_cast hG.trans_le hx
    linarith [mul_pos hβ hp]
  rw [gapTest,ite_eq_left hx] at h
  exact screen_positive he (fun hh => h (prod_eq_zero (mem_univ i) hh))

theorem gap_loss [Fintype V] (hβ : 0 < β) (hG : 0 < G) (h : gapTest K β G F Y x ≠ 1) :
    G ≤ x.length ∧ ∃ i, Y i x ∈ near K (F i x) (2*β*x.length) := by
  have hx : G ≤ x.length := le_of_not_gt (fun hh => h (ite_eq_right hh.not_ge))
  rw [gapTest,ite_eq_left hx] at h
  obtain ⟨i,_,hi⟩ := exists_ne_one_of_prod_ne_one h
  have hp : 0 < (x.length:ℝ) := by exact_mod_cast hG.trans_le hx
  have he : β*x.length < 2*β*x.length := by linarith [mul_pos hβ hp]
  exact ⟨hx,i,mem_filter.mpr ⟨mem_univ _,(screen_loss he hi).le⟩⟩

theorem gap_continuous {W : Type} [TopologicalSpace W] {s : Set W} {R : W → Kernel V}
    (hc : ∀ v z, ContinuousOn (fun q => best (R q) v z) s) (β : ℝ) (G : ℕ)
    (F Y : I → List A → V) (x : List A) :
    ContinuousOn (fun q => gapTest (R q) β G F Y x) s := by
  by_cases hh : G ≤ x.length
  · simp only [gapTest,hh,ite_true]
    exact continuousOn_finsetProd _ fun i _ => (screen_continuous _ _).comp_continuousOn (hc _ _)
  simpa only [gapTest,ite_eq_right hh] using
    (continuousOn_const (s := s) (c := (1:ℝ)))

end LinearCycles.Intervals
end
