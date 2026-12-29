module

public import LinearCycles.ReturnCross

/-! Bounds shared by all component laws are preserved under any fixed mixture, including when constituent record types vary. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

variable {F : I → Kernel V} {T : I → Type} [∀ i, Fintype (T i)] {w : I → ℝ}
    (D : ∀ i, Paths X (F i) (T i)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)

theorem mix_measure (f : ∀ i, T i → ℝ) (u v : V) :
    (Paths.mixture D hw hn).measure (fun z => f z.1 z.2) u v =
      ∑ i, w i * (D i).measure (f i) u v := by
  simp only [Paths.measure,Fintype.sum_sigma,Paths.mixture,Paths.blendValue,mul_assoc,← Finset.mul_sum]

include hw hn in
theorem average_le {h : I → ℝ} (hh : ∀ i, h i ≤ M) : ∑ i, w i * h i ≤ M := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hw i)).trans_eq ?_
  rw [← Finset.sum_mul,hn,one_mul]

theorem mix_bound (f : ∀ i, T i → Counts) (h : ∀ i, Bounds (D i) (f i) M δ) :
    Bounds (Paths.mixture D hw hn) (fun z => f z.1 z.2) M δ := by
  constructor
  · rw [Paths.mixture_bill D hw hn (fun i z => (f i z).seen)]
    exact average_le hw hn fun i => (h i).seen
  · intro u v
    rw [mix_measure D hw hn (fun i z => (f i z).wide)]
    exact average_le hw hn fun i => (h i).wide _ _
  · intro u
    simp only [row,mix_measure D hw hn (fun i z => (f i z).front)]
    rw [sum_comm]
    simp only [← Finset.mul_sum]
    exact average_le hw hn fun i => (h i).front u
  · intro v
    simp only [col,mix_measure D hw hn (fun i z => (f i z).back)]
    rw [sum_comm]
    simp only [← Finset.mul_sum]
    exact average_le hw hn fun i => (h i).back v
  rw [Paths.mixture_bill D hw hn (fun i z => (f i z).cost)]
  exact average_le hw hn fun i => (h i).cost

end Returns
end LinearCycles.Sampling
end
