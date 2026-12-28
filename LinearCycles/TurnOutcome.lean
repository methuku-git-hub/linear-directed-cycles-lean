module

public import LinearCycles.GuardTotals

/-! Per-test risk and the deterministic bound after exposure, using the ordinary forecast of the affected configurations and the individual list bounds. -/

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

def badSum (s : Stage E p J n F₀ D₂) (h : Families U₀ F Y₀ N) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀) (hc : c₀ ≤ exp (1/4))
    (d J₀ : ℕ) (A : Finset (Place p × V)) := badTurn (s.collection h H W hc) J n d J₀ A

def partners (H : Events P Z) (J : ℕ → ι) (n N : ℕ) (x : ∀ i, Ω i) :=
  ∀ j < n, ∀ a, (∑ k ∈ univ.filter (fun k => J j ∈ H.coords k),
    (reveal P (past J (j+1)) (Function.update x (J j) a)).mean (H.value k)) ≤ (N:ℝ)^110

def minor (E : Experiment P V ρ δ N) (J : ℕ → ι) (n F₀ d : ℕ)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀)
    (x : ∀ i, Ω i) :=
  ∀ j < n, ∀ A k, current E J j F₀ (W k) x A ≤ strongCost N d

variable (hd : δ ≤ 1/10) (hu : enough H F₀ J₀ W)
include hd hu

theorem sum_risk (he : Exponents J₀ d D₂ F₀) (A : Finset (Place p × V)) :
    (independent P).prob (s.badSum h H W hc d J₀ A) ≤ exp (-((N:ℝ)^20)) :=
  (s.groups h H W hc).turn_risk he s.injective (s.turn_ready h H W hc hd hu)
    s.scale.large (s.site.trans s.scale.rate) h.size A

theorem sum_bound (hp : partners H J n N x) (hm : minor E J n F₀ d W x)
    (hx : ∀ A, ¬ s.badSum h H W hc d J₀ A x) (A : Finset (Place p × V)) :
    s.observed H W x A ≤ 2*average H F₀ W A + cutoff N (10*J₀) := by
  have hc' : (s.groups h H W hc).controlled J n d x := by
    intro j hj B k _
    rw [s.family_subtotal]
    exact hm j hj B k
  have ha := (s.groups h H W hc).turn_stable s.injective (s.turn_ready h H W hc hd hu)
    hd hp hc' hx le_rfl A
  refine (s.closing h H W hc A x).trans ?_
  linarith only [(le_abs_self _).trans ha,s.opening h H W hc hd A x]

end Stage

end LinearCycles.Guards
end
