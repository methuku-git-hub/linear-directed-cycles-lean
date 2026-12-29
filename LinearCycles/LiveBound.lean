module

public import LinearCycles.TurnOutcome
public import LinearCycles.IdleDisclosures
public import LinearCycles.PassLocal

/-! Aggregate observations with individual controls only for events still possible. The same test provides a local simultaneous estimate for every marking. -/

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
variable [Fintype Z]
open Collection.Groups
namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Families U₀ F Y₀ N) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀) (hc : c₀ ≤ exp (1/4))


variable (hd : δ ≤ 1/10) (hu : enough H F₀ J₀ W)
include hd hu

theorem live_sum_bound (hs : (independent P).mass x ≠ 0) (hp : partners H J n N x)
    (hm : liveMinor E J n F₀ d H W x)
    (hx : ∀ A, ¬ s.badSum h H W hc d J₀ A x) (A : Finset (Place p × V)) :
    s.observed H W x A ≤ 2*average H F₀ W A + cutoff N (10*J₀) := by
  have ha : (s.collection h H W hc).stable J n x (cutoff N (10*J₀)) := by
    refine (s.collection h H W hc).all_steps (U := (N:ℝ)^110) (b := turnCost N d)
      (by unfold cutoff; positivity) (fun A => s.turn_ready h H W hc hd hu A x)
      (fun k ht _ B a ha => ?_) hx n le_rfl
    refine (s.groups h H W hc).viable_jump (b := strongCost N d) (L := (N:ℝ)^110)
      hs hd (fresh J s.injective k ht) (by unfold strongCost cutoff; positivity)
      (fun i _ hi => ?_) (hp k ht) a ha
    rw [s.family_subtotal]
    exact hm k ht B i hi
  refine (s.closing h H W hc A x).trans ?_
  linarith only [(le_abs_self _).trans (ha A),s.opening h H W hc hd A x]

theorem sum_test {S : Finset ι} (he : Exponents J₀ d D₂ F₀)
    (hl : (s.collection h H W hc).Local S Y) (hy : (Y.card:ℝ) ≤ exp ((N:ℝ)^10)) :
    Reliable P S (Guards.allowance N 1) (fun x => ∀ A, ¬ s.badSum h H W hc d J₀ A x) := by
  have hp := s.scale.pos
  exact hl.reliable s.scale.large h.size hy (by unfold cutoff; positivity : 0 < cutoff N (10*J₀))
    (s.sum_risk h H W hc hd hu he)

end Stage

end LinearCycles.Guards
end
