module

public import LinearCycles.CenterTriples
public import LinearCycles.LocalSample

/-! Walk ranges and atom bounds for the center tests. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L R : Kernel V}
open Prune

def Span (X : Digraph V) (r : ℕ) (K : Kernel V) :=
  ∀ a b, K a b ≠ 0 → ReachWithin X r a b

variable {r s : ℕ}

omit [Fintype V] in
theorem Span.under (h : Span X r K) (a b : V) (e : K a b ≠ 0) :
    ReachWithin (undirected X) r a b :=
  (h _ _ e).map id fun _ _ he => Or.inl he

theorem Span.comp (h : Span X r K) (g : Span X s L) : Span X (r+s) (conv K L) := by
  intro a b e
  by_contra hn
  apply e
  exact sum_eq_zero fun i _ => by
    by_cases hi : K a i = 0
    · rw [hi,zero_mul]
    rw [show L i b = 0 by
      by_contra h'
      exact hn ((h a i hi).trans (g i b h')),mul_zero]

theorem Span.two (h : Span X r K) : Span X (2*r) (Kernel.two K) := by
  rw [two_mul]; exact h.comp h

theorem Span.Q (h : Span X r K) : Span X (3*r) (Kernel.Q K) := by
  intro a b e
  by_cases he : K a b = 0
  · exact ((h.comp h.two) a b (by
      intro hh; exact e (by simp [Kernel.Q,mix,he,hh]))).mono (by omega)
  exact (h a b he).mono (by omega)

theorem conv_max (h : Stochastic X K) {ρ : ℝ} (hm : ∀ a b, L a b ≤ ρ) (x y : V) :
    conv K L x y ≤ ρ := by
  calc
    _ ≤ ∑ v, K x v * ρ := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hm v y) (h.nonneg _ _)
    _ = ρ := by rw [← sum_mul,h.row,one_mul]

variable {τ : ℝ} {T : Triple V} {R' : Digraph V}

def relative (T : Triple V) (a b v : V) := T a v b / outer T a b

theorem relative_sum (T : Triple V) (a b : V) :
    ∑ v, relative T a b v ≤ 1 := by
  unfold relative
  rw [← sum_div]
  change outer T a b / outer T a b ≤ 1
  by_cases he : outer T a b = 0
  · simp [he]
  exact (div_self he).le

theorem relative_pos (h : Pruned X K τ T R') (a b v : V) :
    0 ≤ relative T a b v :=
  div_nonneg (h.nonneg _ _ _) (sum_nonneg (fun i _ => h.nonneg a i b))

theorem relative_cap (h : Pruned X K τ T R') {ρ : ℝ} (hp : 0 ≤ ρ)
    (ht : ∀ a v b, T a v b ≤ ρ * outer T a b) (a b v : V) :
    relative T a b v ≤ ρ := by
  have hn : 0 ≤ outer T a b := sum_nonneg (fun i _ => h.nonneg a i b)
  unfold relative
  rcases hn.eq_or_lt with e|e
  · simpa [← e] using hp
  exact (div_le_iff₀ e).mpr (ht a v b)

theorem relative_range (h : Pruned X K τ T R') (hg : Span X r K)
    (a b v : V) (he : relative T a b v ≠ 0) :
    ReachWithin X (2*r) a b ∧ ReachWithin X r a v := by
  have hn : T a v b ≠ 0 := fun e => he (by simp [relative,e])
  rw [(h.discrete _ _ _).resolve_left hn] at hn
  have h₁ := hg _ _ (left_ne_zero_of_mul hn)
  have h₂ := hg _ _ (right_ne_zero_of_mul hn)
  exact ⟨(h₁.trans h₂).mono (by omega),h₁⟩

theorem relative_accuracy (h : Pruned X K τ T R') {Z : Finset V} {B t : ℝ}
    {a b : V} (ha : Accurate Z B t (relative T a b)) :
    |B * ∑ v ∈ Z, T a v b - outer T a b| ≤ t * outer T a b := by
  have hn (v : V) : relative T a b v * outer T a b = T a v b := by
    by_cases hz : outer T a b = 0
    · have hh : T a v b ≤ outer T a b :=
        single_le_sum (fun i _ => h.nonneg a i b) (mem_univ v)
      rw [hz,mul_zero]; exact le_antisymm (h.nonneg _ _ _) (hh.trans_eq hz)
    exact div_mul_cancel₀ _ hz
  have h₀ : 0 ≤ outer T a b := sum_nonneg (fun i _ => h.nonneg a i b)
  have hu := mul_le_mul_of_nonneg_right ha h₀
  rw [← abs_of_nonneg h₀,← abs_mul,abs_of_nonneg h₀,sub_mul,mul_assoc,sum_mul,sum_mul] at hu
  simp_rw [hn] at hu
  exact hu

end LinearCycles.Kernel
end
