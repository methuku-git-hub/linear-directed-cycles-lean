module

public import LinearCycles.TourMetric

/-! Each site is in few end sets, since every end incidence consumes a positive part of the column budget. Bound the number of sites reached through one such incidence. -/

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

def members (v : V) := univ.filter fun a => v ∈ p.lists.ends a
def adjacent (v : V) := insert v ((p.members v).biUnion p.lists.ends)

include hm in
theorem members_count (hc : ChargeScale s.size) (v : V) :
    (p.members v).card ≤ s.size^D₂ := by
  have h := p.pins hm
  have hh : ((p.members v).card:ℝ) * trialRate s.size D₂ ≤ 1 := by
    refine le_trans ?_ ((h.column v).trans hc.cap)
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun a ha => p.pin_lower (a := a) (mem_filter.mp ha).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h.nn i v))
  have hn := hs.ready.sites.pos
  rw [trialRate,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hh
  exact_mod_cast hh

include hm in
theorem adjacent_count (hc : ChargeScale s.size) (v : V) :
    (p.adjacent v).card ≤ s.size^(D₂+(D₂+2)+1) := by
  have h : ((p.members v).biUnion p.lists.ends).card ≤ s.size^(D₂+(D₂+2)) := by
    refine card_biUnion_le.trans (le_trans (b := ∑ _ ∈ p.members v, s.size^(D₂+2))
      (sum_le_sum fun a _ => (p.site_data a).middle_size) ?_)
    rw [sum_const,smul_eq_mul,pow_add _ D₂ (D₂+2)]
    exact Nat.mul_le_mul_right _ (p.members_count hm hc v)
  unfold adjacent
  refine (card_insert_le _ _).trans ?_
  have ht := s.size_two
  rw [pow_succ _ (D₂+(D₂+2))]
  have hh : 1 ≤ s.size^(D₂+(D₂+2)) := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem vicinity_count {N : ℕ} (hN : 1 ≤ (N:ℝ)) (ho : S₀.Ordered)
    (hv : S₀.Volume A) (hk : S₀.inflation N ≤ (N:ℝ)^K) (v : V) :
    (S₀.vicinity v (4*S₀.height)).card ≤ N^K := by
  have hh : 1 ≤ (S₀.height:ℝ) := by
    exact_mod_cast (by have := S₀.above _ ho.top; omega : 1 ≤ S₀.height)
  have h₁ := hv.bound v (4*S₀.height) (by linarith)
  suffices ((S₀.vicinity v (4*S₀.height)).card:ℝ) ≤ (N:ℝ)^K by exact_mod_cast this
  refine h₁.trans (le_trans ?_ hk)
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ hN))
  rw [exp_le_exp,horizon]
  have ha := hv.wide
  have hw := Nat.cast_nonneg (α := ℝ) S₀.width
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg S₀.height),
    mul_nonneg hw (Nat.cast_nonneg S₀.height)]

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
