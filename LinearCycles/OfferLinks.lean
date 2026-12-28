module

public import LinearCycles.OfferEvents

/-! Summing over all cells that permit a fixed record costs at most the number of such cells times its first weight. Every possible turn is covered after multiplying back by the offer scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
open Guards
variable {R : A → Type} [∀ z, Fintype (R z)] {d : ℝ}
variable [DecidableEq I] {k : ℝ} {N : ℕ} {x : Draw X A} {s : Turn V → Option A}
  {U : I → Finset (Turn V)} {hd : 0 < d}
variable (out : Turn V → Option A) (allow : I → Finset (Turn V)) (L : A → Type)
    (hk : 1 ≤ k) (hb : 1 ≤ d/k)

omit [DecidableEq I] in
theorem snd_fiber (g : I × Config V R → ℝ) (z : Config V R) :
    Stage.fiberWeight Prod.snd g z = ∑ i, g (i,z) := by
  rw [Stage.fiberWeight,Finset.sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single z]
  · simp
  · intro w _ hw
    simp [hw]
  simp

theorem offers_link (hd : 0 < d) (R : A → Type) [∀ z, Fintype (R z)]
    (hs : ∀ q z, out q = some z → record Z W T q x = some z)
    (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10) :
    Stage.linked (events P a Z W T R hd) (offers out allow R hk hb) x Prod.snd (10^10) := by
  intro z
  rw [snd_fiber]
  simp_rw [offers_mean]
  by_cases h : out z.1 = some z.2.1
  · simp only [h,and_true,events,hs _ _ h,ite_true]
    rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc z.1) (by positivity)
  simp only [h,and_false,ite_false,sum_const_zero]
  exact mul_nonneg (by norm_num) ((events P a Z W T R hd).nonneg _ _)

def permitted (out : Turn V → Option A) (allow : I → Finset (Turn V)) (y : I → Bool)
    (z : Config V R) : ℝ :=
  if out z.1 = some z.2.1 ∧ ∃ i, z.1 ∈ allow i ∧ y i then 1 else 0

omit [DecidableEq I] in
theorem offer_cover (y : I → Bool) (z : Config V R) :
    permitted out allow y z ≤ k * Stage.fiberWeight Prod.snd
      (fun l => (offers out allow R hk hb).value l y) z := by
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [snd_fiber,permitted]
  have hn (i : I) (_ : i ∈ univ) := (offers out allow R hk hb).nonneg (i,z) y
  split
  next h =>
    obtain ⟨hz,i,hi,he⟩ := h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum hn (mem_univ i)) hp.le)
    simp [offers,hi,hz,he,hp.ne']
  exact mul_nonneg hp.le (sum_nonneg hn)

end LinearCycles.Sampling
end
