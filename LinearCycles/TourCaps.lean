module

public import LinearCycles.TourPins

/-! Check the strong and bulk caps and the initial loads using the original classifications. Reserved vertices are absent from every selectable footprint. -/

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

theorem strong_visible {q : p.Choice} (hv : v ∈ p.lists.foot q)
    (h : p.lists.strong q.1 v) (hd : d ≤ D₂) : (p.piece q.1).sites.strong s.size d v := by
  rcases h with h|h
  · have hh : (p.piece q.1).sites.site v ≤ reserveLevel s.size :=
      le_of_not_gt fun hu => (p.free_mem hv).2 ((p.piece q.1).sites.mem_reserved.mpr hu)
    have ht : cutoff s.size D₂ ≤ cutoff s.size d := by
      rw [cutoff_eq,cutoff_eq]
      exact ListChoice.Scheme.rate_anti (size_ge_one s) hd
    exact lt_of_not_ge fun he => h ((p.piece q.1).sites.mem_middle.mpr ⟨ht.trans he,hh⟩)
  exact h

include he
theorem cap_strong (hd : 100*K ≤ d) (a : p.Entry) (v : V) (hv : p.lists.strong a v) :
    (p.limits K).cap a v ≤ trialRate s.size (d/2+K) := by
  have hn := size_ge_one s
  have hd' := he.first
  have h₂ := he.second
  by_cases hh : v ∈ p.lists.ends a
  · have hs' : (p.piece a).sites.site v ≤ cutoff s.size d :=
      (Or.resolve_left hv (not_not.mpr hh)).le
    rw [p.cap_end hh,p.pin_value hh]
    have hx : Sites.inflation s.size ≤ s.size :=
      rpow_le_self_of_one_le hn (by norm_num)
    refine (mul_le_mul hx hs' ((p.piece a).sites.site_unit v).1 (Nat.cast_nonneg _)).trans ?_
    rw [cutoff_eq]
    refine le_trans ?_ (ListChoice.Scheme.rate_anti hn (show d/2+K ≤ d-1 by omega))
    have hp := hs.ready.sites.pos
    rw [trialRate,trialRate,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
      div_mul_eq_mul_div,← pow_succ',show d-1+1 = d by omega,div_self (by positivity)]
  rw [p.cap_bulk hh]
  exact ListChoice.Scheme.rate_anti hn (by omega)

theorem cap_outside (K : ℕ) (a : p.Entry) (v : V) (hv : v ∉ p.lists.ends a) :
    (p.limits K).cap a v ≤ trialRate s.size (2*d) := by
  rw [p.cap_bulk hv]
  exact ListChoice.Scheme.rate_anti (size_ge_one s) (by have := he.second; omega)

include hm
theorem end_load (K : ℕ) (a : p.Entry) (v : V) (hv : v ∈ p.lists.ends a) :
    (Limits.tiltCap s.size)^5 * p.lists.site p.initial a v ≤ 4*(p.limits K).cap a v := by
  have hh := p.initial_site he hm a v
  rw [max_eq_left ((p.piece a).sites.mem_middle.mp hv).1] at hh
  rw [p.cap_end hv,p.pin_value hv,Limits.tiltCap_five hs.ready.sites.pos,Sites.inflation,
    mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem bulk_load (a : p.Entry) (v : V) (hv : v ∉ p.lists.ends a) :
    p.lists.site p.initial a v ≤ 4 * trialRate s.size D₂ := by
  by_cases hh : v ∈ (p.piece a).sites.reserved s.size
  · have he : ∀ o, v ∉ p.lists.sites a o := fun _ h => (p.free_iff.mp h).2 hh
    simp only [Lists.site,sum_filter,he,↓reduceIte,sum_const_zero]
    unfold trialRate
    positivity
  have hu : (p.piece a).sites.site v ≤ cutoff s.size D₂ :=
    le_of_not_ge fun h => hv ((p.piece a).sites.mem_middle.mpr ⟨h,
      le_of_not_gt fun h' => hh ((p.piece a).sites.mem_reserved.mpr h')⟩)
  exact (p.initial_site he hm a v).trans_eq (by rw [max_eq_right hu,cutoff_eq])

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
