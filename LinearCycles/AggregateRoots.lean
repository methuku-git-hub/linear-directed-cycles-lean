module

public import LinearCycles.TurnPair
public import LinearCycles.WeightedSets

/-! Relate prices indexed by possible offers to the actual lists at a root, counting each surviving configuration only once. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {J : ℕ → ι} {x : ∀ i, Ω i} {c₀ : ℝ} {A : Finset (I × V)}
variable {E : Experiment P V ρ δ N} {Z : Type} {z : ν} {F₀ D₂ J₀ r : ℕ}
variable {d : ℕ}
variable {p : Plan} {T : Z → Type} [∀ k, Fintype (T k)]
  {F : ∀ k, Sites.Family (T k) (Place p) V} {Y₀ : ∀ k, T k → Finset (Place p)}
  {W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀}
  {U₀ : Finset (Place p)} {B₀ : Finset (Place p × V)} {k : Z}
variable [Fintype Z] {Z' : Type} [Fintype Z'] {idx : Z' → Z}
variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type} [∀ i, Fintype (Ω' i)]
  {P' : ∀ i, Law (Ω' i)} {ρ' δ' : ℝ} {E' : Experiment P' V ρ' δ' N}
  {J' : ℕ → ι'} {n' : ℕ} {x' : ∀ i, Ω' i}
namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (H : Events P Z) (H' : Events P' Z')
variable [Fintype V] {v : V} {f : ∀ k, T k → ℝ} (hf : ∀ k o, 0 ≤ f k o)

def rootWeights (F : ∀ k, Sites.Family (T k) (Place p) V)
    (N D₂ : ℕ) (v : V) (hf : ∀ k o, 0 ≤ f k o) :=
  fun k => rootedPrices (F k) (rooted (F k) v N) N D₂ (hf k)

def finalRoot (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (F : ∀ k, Sites.Family (T k) (Place p) V) (v : V) (hf : ∀ k o, 0 ≤ f k o)
    (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) :=
  fun k => s.witnessResult s' (F k) v (hf k) x x'

theorem paid_root {c : Z → ℝ} {a : ℝ}
    (hb : ∀ k, c k ≤ a * fiberWeight idx (fun l => H'.value l x') k)
    (A : Finset (Place p × V)) :
    (∑ k, scaled F₀ (s.finalRoot s' F v hf x x' k) A * c k) ≤
      a * s'.observed H' (s.incoming (rootWeights F N D₂ v hf) x idx) x' A := by
  exact fiber_payment idx _ (fun l => H'.value l x') c
    (scaled_nonneg (s.finalRoot s' F v hf x x') F₀ A) hb

omit [Fintype Z] in
theorem root_to_actual (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) (k : Z) (c : ℝ) (hc : 0 ≤ c) :
    (∑ o, s.finalMass s' (F k) x x' o * f k o) * c ≤
      2*(scaled F₀ (s.finalRoot s' F v hf x x' k) ∅ * c) := by
  rw [scaled,card_empty,pow_zero,one_mul,← mul_assoc,Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum fun o _ => s.witness_restore s' (F k) v (hf k) x x' o) hc

theorem aggregate_pair {c : Z → ℝ} {a : ℝ} (hc : ∀ k, 0 ≤ c k)
    (hb : ∀ k, c k ≤ a * fiberWeight idx (fun l => H'.value l x') k) :
    (∑ k, (∑ o, s.finalMass s' (F k) x x' o * f k o) * c k) ≤
      2*(a * s'.observed H' (s.incoming (rootWeights F N D₂ v hf) x idx) x' ∅) := by
  refine le_trans (sum_le_sum (s := univ) fun k _ =>
    s.root_to_actual (F := F) (v := v) s' hf x x' k _ (hc k)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (s.paid_root s' H' hf hb ∅) (by norm_num)

end Stage

end LinearCycles.Guards
end
