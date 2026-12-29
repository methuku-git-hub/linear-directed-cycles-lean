module

public import LinearCycles.LossSample

/-! The logarithmic score increment is bounded using the old tangent weights and the sampled matching bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {B' : Board V} {g : V × V → Item Ω → ℝ}
    {x : ∀ i, Option (Ω i)} {H : Finset (I × I)} {t : State I V Ω}
    {f : ∀ i, Ω i} {Z' : V × V → ℕ → ℝ}

theorem log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log (1+y) - log (1+x) ≤ (y-x)/(1+x) := by
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

def inactive (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (x : ∀ i, Option (Ω i)) (g : V × V → Item Ω → ℝ) (a : V × V) (q : Item Ω) :=
  if x q.1 = none then S.tangent D B W a q * g a q else 0

def proxy (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (N : ℕ) (p : ℝ) (x : ∀ i, Option (Ω i)) (g : V × V → Item Ω → ℝ)
    (Z' : V × V → ℕ → ℝ) (a : V × V) :=
  (S.mass D a (S.inactive D B W x g a) + 3*rejectionBudget N p (S.share D B W a)) /
    (1-pace N p) - S.share D B W a - ∑ h ∈ S.steps a, (Z' a h - B.signal a h)

theorem row_shift (hb : B.Admissible) (hw : ∀ q, 0 ≤ W q)
    (he : ∀ q : Item Ω, q.1 ∈ served x H → X q = 0)
    (hg : 0 ≤ g a q ∧ g a q ≤ 3)
    (hc : S.compare D B' X a q ≤ S.compare D B W a q * g a q) :
    S.compare D B' X a q / (S.normal B a * (1+S.load D B W a)) ≤
      S.inactive D B W x g a q +
      3 * (if q.1 ∈ Rejection.covered H then S.tangent D B W a q else 0) := by
  have hn := normal_pos hb S a
  have hl := load_nn hb hw S D a
  have ht := tangent_nn hb hw S D a q
  have hh : S.compare D B' X a q / (S.normal B a * (1+S.load D B W a)) ≤
      S.tangent D B W a q * g a q := by
    unfold tangent
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc (by positivity)
  unfold inactive
  by_cases ho : x q.1 = none
  · rw [ite_eq_left ho]
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (by split <;> [exact ht; exact le_rfl])))
  rw [ite_eq_right ho,zero_add]
  by_cases hr : q.1 ∈ Rejection.covered H
  · rw [ite_eq_left hr,mul_comm (3:ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_left hg.2 ht)
  have hm : q.1 ∈ served x H := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ho⟩,hr⟩
  simp [compare,he q hm,hr]

theorem mass_shift (hb : B.Admissible) (hw : ∀ q, 0 ≤ W q)
    (he : ∀ q : Item Ω, q.1 ∈ served x H → X q = 0)
    (hg : ∀ q ∈ S.rows D a, 0 ≤ g a q ∧ g a q ≤ 3)
    (hc : ∀ q ∈ S.rows D a, S.compare D B' X a q ≤ S.compare D B W a q * g a q)
    (hp : S.paid D B W N p H) :
    S.mass D a (S.compare D B' X a) / (S.normal B a * (1+S.load D B W a)) ≤
      S.mass D a (S.inactive D B W x g a) + 3*rejectionBudget N p (S.share D B W a) := by
  have hu := hp a
  rw [family_subset] at hu
  have hh := sum_le_sum (s := S.rows D a)
    (fun q hq => row_shift hb hw he (hg q hq) (hc q hq))
  rw [← Finset.sum_div,sum_add_distrib,← Finset.mul_sum] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem score_shift (hb : B.Admissible) (hb' : B'.Admissible) (hw : ∀ q, 0 ≤ W q)
    (hu : ∀ q, 0 ≤ X q) (hd : 0 < 1-pace N p) (hn : B'.unit = (1-pace N p)*B.unit)
    (he : ∀ q : Item Ω, q.1 ∈ served x H → X q = 0)
    (hg : ∀ q ∈ S.rows D a, 0 ≤ g a q ∧ g a q ≤ 3)
    (hc : ∀ q ∈ S.rows D a, S.compare D B' X a q ≤ S.compare D B W a q * g a q)
    (hp : S.paid D B W N p H) :
    S.score D B' X a - S.score D B W a ≤ S.proxy D B W N p x g B'.signal a := by
  have hh := div_le_div_of_nonneg_right (mass_shift hb hw he hg hc hp) hd.le
  have hr : S.normal B' a = (1-pace N p)*S.normal B a := by rw [normal,hn,mul_assoc,normal]
  have hm : S.load D B' X a / (1+S.load D B W a) =
      S.mass D a (S.compare D B' X a) / (S.normal B a * (1+S.load D B W a)) /
        (1-pace N p) := by
    unfold load
    rw [hr,← div_mul_eq_div_div,← div_mul_eq_div_div,mul_assoc,mul_comm (1-pace N p)]
  rw [← hm] at hh
  have ht := log_tangent (load_nn hb hw S D a) (load_nn hb' hu S D a)
  rw [sub_div] at ht
  unfold score proxy share
  rw [sum_sub_distrib]
  unfold share at hh
  linarith only [hh,ht]

theorem Controlled.score_shift (hc : S.Controlled N p c M)
    (hk : goal N/2 ≤ phase N p k) (hl : goal N/2 ≤ phase N p (k+1))
    (hr : D.Removed s t (served x H) f)
    (hg : ∀ q ∈ S.rows D a, 0 ≤ g a q ∧ g a q ≤ 3)
    (hu : ∀ q ∈ S.rows D a, S.compare D (S.board N p c M (k+1) Z') t.item a q ≤
      S.compare D (S.board N p c M k Z) s.item a q * g a q)
    (hp : S.paid D (S.board N p c M k Z) s.item N p H) :
    S.score D (S.board N p c M (k+1) Z') t.item a - S.score D (S.board N p c M k Z) s.item a ≤
      S.proxy D (S.board N p c M k Z) s.item N p x g Z' a := by
  refine Scheme.score_shift (hc.admissible hk Z) (hc.admissible hl Z')
    (fun _ => s.nonneg _ _) (fun _ => t.nonneg _ _) ?_ ?_ ?_ hg hu hp
  · linarith only [hc.1.clock.decay.1]
  · change c * phase N p (k+1) = (1-pace N p)*(c * phase N p k)
    rw [phase,phase,pow_succ]
    ring
  intro q hq
  exact t.gone _ (fun hi => (mem_sdiff.mp (hr.waiting ▸ hi)).2 hq) _

end Scheme

end LinearCycles.ListChoice
end
