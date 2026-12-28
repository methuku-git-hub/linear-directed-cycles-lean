module

public import LinearCycles.TurnOutcome

/-! Multiple cells can offer the same turn. Reindex the second sum along a map of configurations and charge each fiber by the sum of its ordinary event probabilities. -/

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

def fiberWeight (idx : Z' → Z) (g : Z' → ℝ) (k : Z) :=
  ∑ l ∈ univ.filter (fun l => idx l = k), g l

theorem fiber_sum (idx : Z' → Z) (a : Z → ℝ) (b : Z' → ℝ) :
    ∑ l, a (idx l) * b l = ∑ k, a k * fiberWeight idx b k := by
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset Z')) (t := univ)
    (g := idx) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun k _ => ?_
  rw [fiberWeight,Finset.mul_sum]
  exact sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]

theorem monotone_fiber (idx : Z' → Z) (a : Z → ℝ) (b : Z' → ℝ) (c : Z → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, fiberWeight idx b k ≤ M * c k) :
    ∑ l, a (idx l) * b l ≤ M * ∑ k, a k * c k := by
  rw [fiber_sum idx a b,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb k) (ha k)

def incoming (s : Stage E p J n F₀ D₂)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀)
    (x : ∀ i, Ω i) (idx : Z' → Z) := fun l => s.after (W (idx l)) x

omit [Fintype Z] [Fintype Z'] in
theorem scaled_nonneg (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀)
    (F₀ : ℕ) (A : Finset (Place p × V)) (k : Z) : 0 ≤ scaled F₀ (W k) A :=
  mul_nonneg (by unfold markFactor; positivity) (sum_nonneg fun _ _ => (W k _).nonneg A)

def linked (H : Events P Z) (H' : Events P' Z') (x : ∀ i, Ω i) (idx : Z' → Z) (M : ℝ) :=
  ∀ k, fiberWeight idx (fun l => (independent P').mean (H'.value l)) k ≤ M * H.value k x

theorem transfer (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀)
    (hh : linked H H' x idx M) (A : Finset (Place p × V)) :
    average H' F₀ (s.incoming W x idx) A ≤ M * s.observed H W x A := by
  exact monotone_fiber idx (fun k => scaled F₀ (s.after (W k) x) A)
    (fun l => (independent P').mean (H'.value l)) (fun k => H.value k x)
    (scaled_nonneg (fun k => s.after (W k) x) F₀ A) hh

theorem fiber_payment (idx : Z' → Z) (a : Z → ℝ) (b : Z' → ℝ) (c : Z → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, c k ≤ M * fiberWeight idx b k) :
    ∑ k, a k * c k ≤ M * ∑ l, a (idx l) * b l := by
  rw [fiber_sum idx a b,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc k) (ha k)

end Stage

end LinearCycles.Guards
end
