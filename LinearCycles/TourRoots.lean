module

public import LinearCycles.TourCaps

/-! Transfer test sums on a strong row from normalized lists to the original core occurrences. This applies to both pair counts and exponential moments. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}
variable {I : Type} {U : Finset I} {z : I → V} {S : Finset V}
open ListChoice
variable {q q' : p.Choice} {a' : p.Entry} {o : p.Options a'} {w : V}
    (hm : TourMargins s.size)
open ListChoice.Lists
variable {K : ℕ}
open ListChoice.Scheme
variable {A : ℝ} {S₀ : Scheme V}

theorem hit_one {q : p.Choice} (hv : v ∈ p.lists.foot q) :
    (p.piece q.1).hit v q.2.val = 1 := ite_eq_left (p.free_mem hv).1

include he hm

theorem transfer_family (a : p.Entry) (g : p.Choice → ℝ) (f : (p.piece a).words → ℝ)
    (hf : ∀ o, 0 ≤ f o)
    (hg : ∀ o : p.Options a, g ⟨a,o⟩ ≤ f o.val) :
    ∑ q, Limits.family p.initial.item a q * g q ≤ 2 * ∑ o, p.weightAt a o * f o := by
  rw [Fintype.sum_sigma,sum_eq_single_of_mem a (mem_univ _)]
  · simp only [Limits.family,↓reduceIte]
    exact p.normalized_le he hm a _ f (fun _ => hf _)
      (fun o => mul_le_mul_of_nonneg_left (hg o) (p.initial.nonneg a o))
  exact fun b _ hb => by simp [Limits.family,hb]

theorem transfer_roots (v w : V) (g : p.Choice → ℝ) (f : ∀ b : s.Core, b.words → ℝ)
    (hf : ∀ b o, 0 ≤ f b o)
    (hg : ∀ q, rooted p.lists (v,w) q → g q ≤ f (p.piece q.1) q.2.val) :
    ∑ q ∈ pairRows p.lists (v,w), p.initial.item q * g q ≤ 2 * p.strongSum v f := by
  let b (a : p.Entry) (o : p.Options a) :=
    if rooted p.lists (v,w) ⟨a,o⟩ then p.initial.weight a o * g ⟨a,o⟩ else 0
  have heq : (∑ q ∈ pairRows p.lists (v,w), p.initial.item q * g q) =
      ∑ a : p.Entry, ∑ o, b a o := by
    rw [pairRows,sum_filter,Fintype.sum_sigma]
    rfl
  rw [heq,Fintype.sum_sigma,strongSum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l : s.Index (p.record i) =>
    (p.family i l).sites.strong s.size d v) (fun l => ∑ o, b ⟨i,l⟩ o), Finset.mul_sum]
  refine add_le_of_le_of_nonpos (sum_le_sum fun l _ => ?_) (sum_nonpos fun l _ => ?_)
  · let a : p.Entry := ⟨i,l.val⟩
    refine p.normalized_le he hm a (b a) (f (p.piece a)) (fun _ => hf _ _) fun o => ?_
    unfold b
    split
    next h => exact mul_le_mul_of_nonneg_left (hg _ h) (p.initial.nonneg a o)
    exact mul_nonneg (p.initial.nonneg _ _) (hf _ _)
  refine sum_nonpos fun o _ => ?_
  unfold b
  split
  next h =>
    exact (l.property (p.strong_visible (q := ⟨⟨i,l.val⟩,o⟩) h.2.1 h.1 he.limits.2.1)).elim
  exact le_rfl

theorem transfer_pair (v w : V) :
    ∑ q ∈ pairRows p.lists (v,w), p.initial.item q ≤ 2 * p.strongSum v (pairTest v w) := by
  refine le_trans (b := ∑ q ∈ pairRows p.lists (v,w), p.initial.item q * 1) (by simp) ?_
  refine p.transfer_roots he hm v w (fun _ => 1) _ (pairTest_nn v w) fun q h => ?_
  rw [pairTest,p.hit_one h.2.1,p.hit_one h.2.2,mul_one]

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
