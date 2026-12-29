module

public import LinearCycles.ListFamily
public import LinearCycles.Sampled

/-! Cut and degree bounds for each color persist after any further deletion meeting the one-thousandth allowance on every tested list. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable (D : Rules (Arc V) (Outcome X A)) {x : Draw X A}
open Region
variable {r F : ℕ} {U : Record.Decoder V} {Z : Finset V} {W : Kernel V} {τ m ℓ : ℝ}
variable (h : ListScale k p m ℓ) (net : Network X r τ m Z W) (hs : τ ≤ 1/10^6)
  (hc : Counted X r m ℓ Z W F U) (hv : ∀ v, ((around X (100*r) v).card : ℝ) ≤ exp ℓ)
  (hd : D.reads zone) (hb : Short X r D.uses)
  (ha : Intensity (arcLaw X a) (color X) Z W p)
variable {Y : Finset (Arc V)} {w : D.Id → ℝ}

def smallRemoval (X : Digraph V) (r F : ℕ) (U : Record.Decoder V) (ℓ m p : ℝ) (Z : Finset V)
    (W : Kernel V) (Y : Finset (Arc V)) :=
  ∀ l : Test Z (admissible X r U ℓ m Z W F),
    (∑ b ∈ mask X r U ℓ W l, indicator Y b) ≤ p * Tests.budget X r U ℓ W l / 1000

omit [Fintype V] in
theorem trimmed_sum (R : Finset (Arc V)) :
    ∑ b ∈ M, indicator (R \ Y) b ≤ ∑ b ∈ M, indicator R b := by
  refine sum_le_sum fun b _ => ?_
  by_cases h : b ∈ R <;> by_cases hy : b ∈ Y <;> simp [indicator,h,hy]

omit [Fintype V] in
theorem trimmed_lower (R : Finset (Arc V)) :
    ∑ b ∈ M, indicator R b ≤ (∑ b ∈ M, indicator (R \ Y) b) + ∑ b ∈ M, indicator Y b := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases h : b ∈ R <;> by_cases hy : b ∈ Y <;> simp [indicator,h,hy]

def remain (D : Rules (Arc V) (Outcome X A)) (Z : Finset V) (W : Kernel V)
    (x : Draw X A) (w : D.Id → ℝ) (Y : Finset (Arc V)) (d : Bool) :=
  surviving (color X) D.uses Z W (choices x) w d \ Y

variable (hr : D.rank k) (ht : (listTests a D r F k U ℓ m Z W).pass x)
  (hw : Feasible D.uses (fun i => D.fee i x) w)
  (hy : smallRemoval X r F U ℓ m p Z W Y)

omit [Fintype A] in
include hr ht hw hy h ha in
theorem deletions_checked :
    Checked X r F ℓ m p Z W U (indicator (remain D Z W x w Y d)) := by
  intro l
  let M := mask X r U ℓ W l
  let R := surviving (color X) D.uses Z W (choices x) w d
  have hm : M ⊆ arcs Z W := mask_sub _ _ _ _ _ _
  have hu : ¬ listFails a M D k (p * Tests.budget X r U ℓ W l) x := ht l
  have hu' := kept_accurate a M d D h.rank hr hu hw
  have hn := expected_sum (arcLaw X a) (color X) ha M hm d
  unfold meanCount at hu'
  rw [← observed_sum D.uses (color X) (choices x) w d M hm,hn,abs_le] at hu'
  have he := hy l
  have hl := trimmed_lower (Y := Y) M R
  have hh := trimmed_sum (Y := Y) M R
  change |(∑ b ∈ M, indicator (R \ Y) b) - p * ∑ b ∈ M, W b.1 b.2| ≤ _
  rw [abs_le]
  unfold R M at *
  constructor <;> linarith

omit [Fintype A] in
include hr ht hw hy h ha hc net hs in
theorem deletions_sampled : Sampled Z W m p (remain D Z W x w Y) := by
  have hm (d) := deletions_checked a d D h ha hr ht hw hy
  have hb (d) {b : Arc V} (hb : b ∈ remain D Z W x w Y d) :
      b ∈ arcs Z W ∧ color X d b (choices x b) :=
    ((survives D.uses (color X)).mp (mem_sdiff.mp hb).1).1
  refine ⟨fun d _ h' => (hb d h').1,disjoint_left.mpr ?_,?_,?_⟩
  · intro b hf ht'
    exact separate_colors b _ (hb false hf).2 (hb true ht').2
  · intro v hv d c
    simpa only [count_sum] using checked_degree net (hm c) hs h.mass h.rate v hv d
  intro S hS d c
  simpa only [count_sum] using checked_cut net hc (hm c) S hS d

end LinearCycles.Sampling
end
