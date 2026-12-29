module

public import LinearCycles.TrialLaw

/-! First moments of a proposal computed from current list weights, with zero contribution on inactivity. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable (h : D.Trial s p) {T : I → V → ℝ}

def pairSite (D : Lists I V Ω) (s : State I V Ω) (i : I) (v z : V) :=
  ∑ a with v ∈ D.sites i a ∧ z ∈ D.sites i a, s.weight i a

def pairStrong (D : Lists I V Ω) (s : State I V Ω) (v z : V) :=
  ∑ i ∈ s.waiting, if D.strong i v then D.pairSite s i v z else 0

namespace Trial
omit [Fintype I] in
theorem mean_cap (i : I) (f : Option (Ω i) → ℝ) (he : f none = 0)
    (hn : 0 ≤ b) (hf : ∀ a, f (some a) ≤ b) : (h.law i).mean f ≤ p*b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show
    (h.law i).prob (· ≠ none) ≤ p by rw [h.active_prob]; split <;> [exact le_rfl; exact h.pos.le]) hn)
  rw [Law.prob,← Law.scale_right]
  apply Law.mono
  rintro (_|a)
  · simp [he]
  simpa using hf a

omit [Fintype I] in
theorem first (i : I) (f : Option (Ω i) → ℝ) (he : f none = 0)
    (hn : ∀ a, 0 ≤ f (some a)) :
    (h.law i).mean f ≤ 2*p*∑ a, s.weight i a * f (some a) := by
  rw [Law.mean,Fintype.sum_option,he,mul_zero,zero_add,Finset.mul_sum]
  exact sum_le_sum fun a _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.bound i a) (hn a)

omit [Fintype I] in
theorem prob_cap (i : I) (F : Option (Ω i) → Prop) (he : ¬ F none) :
    (h.law i).prob F ≤ 2*p*∑ a with F (some a), s.weight i a := by
  refine (h.first i (Law.flag F) (by simp [Law.flag,he])
    (fun _ => by unfold Law.flag; split <;> norm_num)).trans_eq ?_
  simp only [Law.flag,mul_ite,mul_one,mul_zero,sum_filter]

omit [Fintype I] in
theorem site (i : I) (v : V) :
    (h.law i).prob (fun a => v ∈ D.offered i a) ≤ 2*p*D.site s i v := by
  refine (h.prob_cap i (fun a => v ∈ D.offered i a) (by simp [offered])).trans_eq ?_
  rw [Lists.site,sum_filter,sum_filter]
  refine congrArg (2*p*·) (sum_congr rfl fun a _ => ?_)
  by_cases hv : v ∈ D.sites i a <;> simp [offered,hv]

omit [Fintype I] in
theorem pair (i : I) (v z : V) :
    (h.law i).prob (fun a => v ∈ D.offered i a ∧ z ∈ D.offered i a) ≤ 2*p*D.pairSite s i v z :=
  by
    refine (h.prob_cap i (fun a => v ∈ D.offered i a ∧ z ∈ D.offered i a) (by simp [offered])).trans_eq ?_
    rw [Lists.pairSite,sum_filter,sum_filter]
    refine congrArg (2*p*·) (sum_congr rfl fun a _ => ?_)
    by_cases hv : v ∈ D.sites i a ∧ z ∈ D.sites i a <;> simp only [offered,hv,↓reduceIte]

end Trial

omit [Fintype I] [DecidableEq I] in
theorem site_gone (D : Lists I V Ω) (hi : i ∉ s.waiting) (v : V) : D.site s i v = 0 :=
  sum_eq_zero fun a _ => s.gone i hi a

omit [Fintype I] [DecidableEq I] in
theorem pair_gone (D : Lists I V Ω) (hi : i ∉ s.waiting) (v z : V) : D.pairSite s i v z = 0 :=
  sum_eq_zero fun a _ => s.gone i hi a

omit [Fintype I] [DecidableEq I] in
theorem diagonal (D : Lists I V Ω) (s : State I V Ω) (v : V) :
    D.pairStrong s v v = D.throughStrong s v := by
  simp [pairStrong,throughStrong,pairSite,site]

end Lists

end LinearCycles.ListChoice
end
