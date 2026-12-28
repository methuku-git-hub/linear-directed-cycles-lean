module

public import LinearCycles.Local
public import LinearCycles.OscTail

/-! Two-sided concentration and simultaneous choice for local statistics. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))
open Real

theorem osc_two_sided {f : (∀ i, Ω i) → ℝ} {c : ∀ i, Ω i → ℝ} {b V t : ℝ}
    (ho : Oscillates f c) (hb : ∀ i a, c i a ≤ b) (hb' : 0 < b)
    (hv : 2*b*∑ i, (P i).mean (c i) ≤ V) (hv' : 0 ≤ V) (ht : 0 < t) :
    (independent P).prob (fun y => t < |f y - (independent P).mean f|) ≤
      2 * exp (-(t^2 / (4*(V+b*t)))) := by
  have h' : Oscillates (fun y => -f y) c := by
    intro j x a a'
    rw [neg_sub_neg,abs_sub_comm]
    exact ho j x a a'
  have h₁ := osc_tail P ho hb hb' hv hv' ht
  have h₂ := osc_tail P h' hb hb' hv hv' ht
  rw [two_mul]
  refine le_trans ?_ (((independent P).prob_union _ _).trans (add_le_add h₁ h₂))
  have e : (independent P).mean (fun y => -f y) = -(independent P).mean f := by
    simp [mean,mul_neg]
  rw [e]
  apply Law.mono
  intro y
  split
  next h =>
    have h' : (independent P).mean f + t ≤ f y ∨ -(independent P).mean f + t ≤ -f y := by
      rcases lt_abs.mp h with h|h
      · exact Or.inl (by linarith)
      exact Or.inr (by linarith)
    rw [ite_eq_left h']
  split <;> norm_num

/-- Uniform local choice without a factor counting all the statistics. -/
theorem simultaneous {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset ι) (N : κ → Finset κ)
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (S i) (S j))
    (F : κ → (∀ i, Ω i) → ℝ) (c : κ → ∀ i, Ω i → ℝ)
    (hd : ∀ i, Depends (S i) (F i)) (ho : ∀ i, Oscillates (F i) (c i))
    {b V t : ℝ} (hb : ∀ k i a, c k i a ≤ b) (hb' : 0 < b)
    (hv : ∀ k, 2*b*∑ i, (P i).mean (c k i) ≤ V) (hv' : 0 ≤ V) (ht : 0 < t)
    (h1 : 2 * exp (-(t^2 / (4*(V+b*t)))) ≤ 1/48)
    (h2 : ∀ i, (N i).card * (2 * exp (-(t^2 / (4*(V+b*t))))) ≤ 1/4) :
    ∃ x, ∀ k, |F k x - (independent P).mean (F k)| ≤ t := by
  let A := fun k x => t < |F k x - (independent P).mean (F k)|
  have hs (k : κ) (x y : ∀ i, Ω i) (h : Agree (S k) x y) :
      A k x ↔ A k y := by unfold A; rw [hd k x y h]
  obtain ⟨x,hx⟩ := local_choice_uniform P A S N hs hn (by positivity) h1 h2
    (fun k => osc_two_sided P (ho k) (hb k) hb' (hv k) hv' ht)
  exact ⟨x,fun k => le_of_not_gt (hx k)⟩

omit [∀ i, Fintype (Ω i)] in
theorem sum_osc (f : ∀ i, Ω i → ℝ) (hf : ∀ i a, 0 ≤ f i a) :
    Oscillates (fun y => ∑ i, f i (y i)) f := by
  intro j x a a'
  rw [← sum_sub_distrib,sum_eq_single_of_mem j (mem_univ j)
    (by intro i _ e; simp [e]),Function.update_self,Function.update_self]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf _ _),abs_of_nonneg (hf _ _)])

theorem sum_mean (f : ∀ i, Ω i → ℝ) :
    (independent P).mean (fun y => ∑ i, f i (y i)) = ∑ i, (P i).mean (f i) := by
  rw [Law.sum]
  exact sum_congr rfl fun i _ => coordinate_mean P i (f i)


end LinearCycles.Law
end
