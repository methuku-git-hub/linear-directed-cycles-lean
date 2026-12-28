module

public import LinearCycles.TurnFamilies

/-! The opening sum is bounded by twice the ordinary probability average. The closing sum pays every surviving configuration with its actual event value after deletions. -/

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

def average (H : Events P Z) (F₀ : ℕ)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀) (A : Finset (Place p × V)) :=
  ∑ k, scaled F₀ (W k) A * (independent P).mean (H.value k)

def observed (s : Stage E p J n F₀ D₂) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀)
    (x : ∀ i, Ω i) (A : Finset (Place p × V)) :=
  ∑ k, scaled F₀ (s.after (W k) x) A * H.value k x

theorem opening (hd : δ ≤ 1/10) (A : Finset (Place p × V)) (x : ∀ i, Ω i) :
    ((s.collection h H W hc).tests A).total J 0 x ≤ 2*average H F₀ W A := by
  rw [Tests.total,Fintype.sum_sigma,average,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [scaled,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun o _ => ?_
  have he := (s.collection h H W hc).start (z := (⟨k,o⟩ : Sigma T)) hd (by exact H.size k) A J x
  refine he.trans_eq ?_
  simp only [collection]
  ring

theorem closing (A : Finset (Place p × V)) (x : ∀ i, Ω i) :
    s.observed H W x A ≤ ((s.collection h H W hc).tests A).total J n x := by
  rw [Tests.total,Fintype.sum_sigma,observed]
  refine sum_le_sum fun k _ => ?_
  refine (mul_le_mul_of_nonneg_right
    (s.delivery_le (W k) x (retain_nn _ _ _ _) (retain_le _ _ _ _) A) (H.nonneg k x)).trans ?_
  rw [current,s.full,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun o _ => ?_
  rw [(s.collection h H W hc).actual s.full]
  exact le_rfl

def enough (H : Events P Z) (F₀ J₀ : ℕ)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀) :=
  ∀ A, 2*average H F₀ W A + cutoff N (10*J₀) ≤ (N:ℝ)^110

theorem turn_ready (hd : δ ≤ 1/10) (hu : enough H F₀ J₀ W) :
    readyAt (s.collection h H W hc) J J₀ :=
  fun A y => (add_le_add (s.opening h H W hc hd A y) le_rfl).trans (hu A)

end Stage

end LinearCycles.Guards
end
