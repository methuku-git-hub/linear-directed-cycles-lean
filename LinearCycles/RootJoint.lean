module

public import LinearCycles.AggregateRoots

/-! Joint overlap and small-set bound across configurations at a root. The scaled bound with a factor two to spare pays for restoring the witness on every list. -/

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

theorem root_expansion (c : Z → ℝ) (A : Finset (Place p × V)) :
    markFactor N F₀^A.card * (∑ z : Sigma T, (s.finalRoot s' F v hf x x' z.1 z.2).value A * c z.1) =
      ∑ k, scaled F₀ (s.finalRoot s' F v hf x x' k) A * c k := by
  rw [Fintype.sum_sigma,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [scaled,← Finset.sum_mul,mul_assoc]

theorem aggregate_joint {c : Z → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hb : ∀ k, c k ≤ 1 * fiberWeight idx (fun l => H'.value l x') k)
    (hu : ∀ A, s'.observed H' (s.incoming (rootWeights F N D₂ v hf) x idx) x' A ≤ (N:ℝ)^110/2)
    (hp : ∀ k, (F k).Prepared (p.radius+3) D₂ N)
    (hd : U₀.card ≤ N^2) (hi : ∀ k, (F k).slots ⊆ U₀)
    (hl : LastScale p.radius N) {S : Finset V} (hs : S.card ≤ N^F₀) :
    ∑ k, ∑ o, s.finalMass s' (F k) x x' o * f k o * c k *
      exp (bonus N * ((visitsIn (F k).slots ((F k).visit o) S).card:ℝ)) ≤ 4*(N:ℝ)^110 := by
  have he : 1 * exp (2*(windowSize p.radius N:ℝ)*ρ) *
      exp (2*(windowSize p.radius N:ℝ)*ρ') ≤ 2 :=
    s'.scale.charge s'.site s.incoming_charge
  rw [← Fintype.sum_sigma']
  refine weighted_sets (univ : Finset (Sigma T))
    (fun z => guardSlots (F z.1) (rooted (F z.1) v N) z.2) (fun z => (F z.1).slots)
    (fun z => s.finalRoot s' F v hf x x' z.1 z.2) he hl
    (fun z _ => (rooted_sub _ _ _ _).trans ((F z.1).inside.trans (hi z.1)))
    (fun _ _ => slots_window s.scale _ (fun _ => rfl))
    (fun z _ => rooted_ends (hp z.1) s.scale _ _)
    (by have := s.size; omega : 1 ≤ F₀) hd hs
    (fun z => c z.1) (fun z => s.finalMass s' (F z.1) x x' z.2 * f z.1 z.2 * c z.1)
    (fun z => hc z.1) ?_ ?_
  · intro z _
    rw [← mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (s.witness_restore s' (F z.1) v (hf z.1) x x' z.2) (hc z.1)
  intro A
  rw [s.root_expansion]
  refine (s.paid_root s' H' hf hb A).trans ?_
  rw [one_mul]
  exact hu A

end Stage

end LinearCycles.Guards
end
