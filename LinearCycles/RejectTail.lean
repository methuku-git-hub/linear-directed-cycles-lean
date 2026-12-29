module

public import LinearCycles.RejectPairs
public import LinearCycles.LocalEstimates

/-! A local good event controlling all matchings at once, including loops. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Rejection
open Allocation
variable (P : ∀ i, Law (Ω i)) (E : I × I → (∀ i, Ω i) → Prop)
  (w : I → ℝ) {u ρ : ℝ} {S : Finset I}

def edgeWeight (e : I × I) := Law.flag (E e)

def Safe (u ρ : ℝ) (x : ∀ i, Ω i) :=
  ¬Allocation.risk ends (edgeWeight E) w u (2^2*ρ) x

def incidence (i : I) :=
  through ends (fun e => (independent P).prob (E e)) i

def TwoLocal :=
  ∀ e x y, Agree (ends e) x y → (E e x ↔ E e y)

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem depends (hd : TwoLocal E) (e : I × I) :
    Depends (ends e) (edgeWeight E e) := by
  intro x y h
  simp only [edgeWeight,Law.flag,hd e x y h]

theorem safe_reads (hd : TwoLocal E)
    (hs : ∀ e x, (independent P).mass x ≠ 0 → E e x →
      amount ends w e ≠ 0 → ends e ⊆ S) :
    ReadsOn P S (Safe E w u ρ) := by
  intro x y hx hy ha
  have eq : (fun e => amount ends w e * edgeWeight E e x) =
      (fun e => amount ends w e * edgeWeight E e y) := by
    funext e
    by_cases h : amount ends w e = 0
    · simp [h]
    by_cases h' : ends e ⊆ S
    · rw [depends E hd e x y (fun i hi => ha i (h' hi))]
    have a : ¬ E e x := fun he => h' (hs e x hx he h)
    have b : ¬ E e y := fun he => h' (hs e y hy he h)
    simp [edgeWeight,Law.flag,a,b]
  unfold Safe Allocation.risk
  rw [eq]

theorem reliable (hd : TwoLocal E)
    (hs : ∀ e x, (independent P).mass x ≠ 0 → E e x →
      amount ends w e ≠ 0 → ends e ⊆ S)
    (hw : ∀ i, 0 ≤ w i) (hu : 0 < u) (hr : 0 < ρ)
    (he : ∑ i, w i * incidence P E i ≤ u/10) :
    Reliable P S (u/(2*(2^2*ρ))) (Safe E w u ρ) := by
  refine ⟨safe_reads P E w hd hs,?_⟩
  simp only [Safe,not_not]
  apply Allocation.risk_prob ends P ends (edgeWeight E) w _ (depends E hd)
    (fun _ _ h => h) hw hu (by positivity) he
  intro e x
  unfold edgeWeight Law.flag
  split <;> norm_num

omit [∀ i, Fintype (Ω i)] in
theorem loss (hw : ∀ i, 0 ≤ w i) (hr : 0 < ρ) (hb : ∀ i, w i ≤ ρ)
    {x : ∀ i, Ω i} (hx : Safe E w u ρ x)
    {H : Finset (I × I)} (h : Matching (fun e => E e x) H) :
    ∑ i ∈ covered H, w i < u := by
  by_contra! hu
  apply hx
  apply Allocation.risk_of_feasible ends (edgeWeight E) w hw (by norm_num : (0:ℝ) < 2) hr
    ends_card hb h.feasible
  simp only [h.through,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact hu

end Rejection

end LinearCycles.ListChoice
end
