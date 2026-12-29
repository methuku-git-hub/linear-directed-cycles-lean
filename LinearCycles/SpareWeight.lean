module

public import LinearCycles.FamilyBonus
public import LinearCycles.WeightedSets
public import LinearCycles.IncomingCosts

/-! Reserve a factor of two for the contribution of comparison sites omitted outside a local ball. Both estimates retain the original final polynomial. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}
variable {w : T → ℝ}
variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type} [∀ i, Fintype (Ω' i)]
  {P' : ∀ i, Law (Ω' i)} {ρ' δ' : ℝ} {E' : Experiment P' V ρ' δ' N}
  {J' : ℕ → ι'} {n' : ℕ} {x' : ∀ i, Ω' i} {u' : T → ℝ}
variable [Fintype V]
namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)

theorem family_twice (hp : F.Prepared (p.radius+3) D₂ N) (hl : LastScale p.radius N)
    (hw : ∀ o, 0 ≤ w o) (h : Starts F₀ (gained F N D₂ hw))
    (hx : s.passed h.ready x) (hx' : s'.passed (s.after_ready h hx) x')
    {S : Finset V} (hs : S.card ≤ N^F₀) :
    (∑ o, 2*(s.finalMass s' F x x' o * w o) *
        exp (bonus N * ((visitsIn F.slots (F.visit o) S).card:ℝ))) ≤ 4*(N:ℝ)^110 := by
  have hc : 1 * exp (2*(windowSize p.radius N:ℝ)*ρ) *
      exp (2*(windowSize p.radius N:ℝ)*ρ') ≤ 2 :=
    s'.scale.charge s'.site (by rw [one_mul]; exact s.scale.fee s.site)
  let : DecidableEq (Place p) := fun _ _ => Classical.propDecidable _
  have he : (F.slots \ F.deep).card ≤ 2*windowSize p.radius N := by
    refine hp.ends.trans ?_
    rw [windowSize,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  simp_rw [← s.gained_final s' F hw x x']
  refine weighted_sets univ (guardSlots F (fun _ => F.deep)) (fun _ => F.slots)
    (s'.after (s.after (gained F N D₂ hw) x) x') hc hl (fun _ _ => F.inside)
    (fun _ _ => slots_window s.scale _ (fun _ => rfl)) (fun _ _ => he)
    (by have := s.size; omega : 1 ≤ F₀) h.count hs (fun _ => 1) _ (fun _ => zero_le_one) ?_ ?_
  · intro o _
    rw [mul_one]
  intro A
  simp only [mul_one]
  have hu := s.final_le s' h hx (retain_nn E F D₂ x) (retain_le _ _ _ _) hx'
    (retain_nn E' F D₂ x') (retain_le _ _ _ _) A
  refine hu.trans ?_
  have h₀ : cutoff N (3*D₂) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.one)
  have h₁ : (200:ℝ) ≤ N := by exact_mod_cast s.scale.large
  linarith only [h.value A,h₀,h₁,le_self_pow₀ s.one (by decide : 110 ≠ 0)]


theorem twice_price {b M : ℝ} {J₀ : ℕ} (hn : 200 ≤ N) (ha : b ≤ (N:ℝ)^4)
    (hm : 0 ≤ M) (hm' : M ≤ (N:ℝ)^100) :
    2*secondPrice N J₀ M b ≤ (N:ℝ)^110/2 := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 1 ≤ (N:ℝ) := by linarith
  have hh : cutoff N (10*J₀) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have he := (mul_le_mul_of_nonneg_left (first_price hn ha J₀) hm).trans
    (mul_le_mul_of_nonneg_right hm' (by positivity))
  have hd := power_pay (k := 100+4) (l := 110) hn (by decide)
  have hf := one_le_pow₀ hp (n := 100+4)
  rw [pow_add] at hd hf
  rw [secondPrice]
  linarith only [he,hh,hd,hf]


end Stage

end LinearCycles.Guards
end
