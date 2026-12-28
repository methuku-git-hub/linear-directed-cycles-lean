module

public import LinearCycles.RecordEvents
public import LinearCycles.Sampling

/-! After the first sample the surviving records are fixed. The second sample consists of independent offer indicators. We count each eligible record once per offer that permits its turn. -/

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


def bids (I : Type) (hb : 1 ≤ d/k) : I → Law Bool := fun _ => coin (d/k) hb

def fixed (I : Type) [DecidableEq I] (hb : 1 ≤ d/k) (out : Turn V → Option A)
    (L : A → Type) : Events (bids I hb) (Config V L) where
  value z _ := if out z.1 = some z.2.1 then 1 else 0
  coords _ := ∅
  localize _ _ _ _ := rfl
  nonneg _ _ := by split <;> norm_num
  size _ := by simp

def offers (out : Turn V → Option A) (allow : I → Finset (Turn V)) (L : A → Type)
    (hk : 1 ≤ k) (hb : 1 ≤ d/k) : Events (bids I hb) (I × Config V L) where
  value z y := if z.2.1 ∈ allow z.1 ∧ out z.2.1 = some z.2.2.1 then
    if y z.1 then k⁻¹ else 0 else 0
  coords z := {z.1}
  localize z y y' h := by simp only [h z.1 (mem_singleton_self _)]
  nonneg _ _ := by have : 0 < k := lt_of_lt_of_le zero_lt_one hk
                   split <;> [split; skip] <;> positivity
  size _ := by simp

variable (out : Turn V → Option A) (allow : I → Finset (Turn V)) (L : A → Type)
    (hk : 1 ≤ k) (hb : 1 ≤ d/k)

theorem fixed_partners (order : ℕ → I) (n N : ℕ) (y : I → Bool) :
    Stage.partners (fixed I hb out R) order n N y := by
  intro j _ t
  simp [fixed]

theorem fixed_link (hd : 0 < d) (R : A → Type) [∀ z, Fintype (R z)]
    (hs : ∀ q z, out q = some z → record Z W T q x = some z) :
    Stage.linked (events P a Z W T R hd) (fixed I hb out R) x id d := by
  intro z
  simp only [Stage.fiberWeight,Finset.sum_filter,id_eq,sum_ite_eq',mem_univ,ite_true,fixed,Law.mean_const]
  by_cases h : out z.1 = some z.2.1
  · simp [events,h,hs _ _ h,hd.ne']
  rw [ite_eq_right h]
  exact mul_nonneg hd.le ((events P a Z W T R hd).nonneg z x)

omit [Fintype V] [Fintype A] [∀ z, Fintype (R z)] in
theorem offers_mean (i : I) (z : Config V R) :
    (independent (bids I hb)).mean ((offers out allow R hk hb).value (i,z)) =
      if z.1 ∈ allow i ∧ out z.1 = some z.2.1 then d⁻¹ else 0 := by
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h₁ := coordinate_mean (bids I hb) i (fun b => if b then k⁻¹ else 0)
  by_cases e : z.1 ∈ allow i ∧ out z.1 = some z.2.1
  · simp only [offers,e.1,e.2]
    refine h₁.trans ?_
    simp [mean,bids,coin,inv_div]
    rw [div_mul_eq_mul_div,mul_inv_cancel₀ hp.ne',one_div]
  simp [offers,e]

end LinearCycles.Sampling
end
