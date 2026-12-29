module

public import LinearCycles.TourLists

/-! Normalize the positive mass in each family. Transfer upper estimates with the factor two, keeping the deleted words at zero in the original sums. -/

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

theorem initial_sum (a : p.Entry) :
    (∑ o : p.Options a, p.weightAt a o.val) = p.totalAt a := by
  simpa only [mul_one,totalAt] using p.entry_sum a (fun _ => 1)

theorem start_live (a : p.Entry) (o : p.Options a) :
    0 < (p.piece a).sites.start s.size D₂ o.val :=
  p.draws.starts (o.property.trans_le (p.mass_bounds _ _ _).2)

theorem original_live (a : p.Entry) (o : p.Options a) :
    0 < (p.piece a).sites.law.mass o.val :=
  (p.start_live a o).trans_le ((p.piece a).sites.start_le _ _ _).2

theorem site_data (a : p.Entry) :
    (p.piece a).sites.Prepared (s.p.radius+3) D₂ s.size :=
  (p.piece a).block.prepared (s.live _) hs.ready.sites (s.length_le _) _

include he hm
theorem total_lower (a : p.Entry) : 1/2 ≤ p.totalAt a := by
  refine le_trans (by norm_num : (1:ℝ)/2 ≤ 999/1000) ?_
  exact (p.mass_total he hm a.1 a.2).1

theorem options_nonempty (a : p.Entry) : Nonempty (p.Options a) := by
  have hu := p.total_lower he hm a
  rw [← p.initial_sum] at hu
  obtain ⟨o,_,_⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le hu))
  exact ⟨o⟩

theorem initial_unit (a : p.Entry) : Lists.rawAmount p.initial a = 1 := by
  simp only [Lists.rawAmount,initial,← Finset.sum_div,p.initial_sum]
  exact div_self ((by norm_num : (0:ℝ) < 1/2).trans_le (p.total_lower he hm a)).ne'

theorem weight_upper (a : p.Entry) (o : p.Options a) :
    p.initial.weight a o ≤ 2 * p.weightAt a o.val := by
  change p.weightAt a o.val / p.totalAt a ≤ _
  have hu := p.total_lower he hm a
  rw [div_le_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le hu)]
  linarith only [mul_le_mul_of_nonneg_left hu o.property.le]

theorem normalized_le (a : p.Entry) (g : p.Options a → ℝ) (f : (p.piece a).words → ℝ)
    (hf : ∀ o : p.Options a, 0 ≤ f o.val)
    (hg : ∀ o, g o ≤ p.initial.weight a o * f o.val) :
    ∑ o, g o ≤ 2 * ∑ o, p.weightAt a o * f o := by
  rw [← p.entry_sum,Finset.mul_sum]
  exact sum_le_sum fun o _ => (hg o).trans
    ((mul_le_mul_of_nonneg_right (p.weight_upper he hm a o) (hf o)).trans_eq (mul_assoc _ _ _))

theorem initial_site (a : p.Entry) (v : V) :
    p.lists.site p.initial a v ≤ 4 * max ((p.piece a).sites.site v) (cutoff s.size D₂) := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (p.mass_site he a.1 a.2 v) zero_le_two).trans_eq
    (by change 2 * (2 * max ((p.piece a).sites.site v) _) = _; ring))
  unfold Lists.site
  rw [sum_filter]
  refine (p.normalized_le he hm a _ (fun o => if Guards.visits (p.piece a).sites v o then 1 else 0)
    (fun _ => by split <;> norm_num) ?_).trans_eq ?_
  · intro o
    by_cases h : v ∈ p.lists.sites a o
    · rw [ite_eq_left h,ite_eq_left (p.free_iff.mp h).1,mul_one]
    rw [ite_eq_right h]
    exact mul_nonneg (p.initial.nonneg _ _) (by split <;> norm_num)
  simp only [mul_ite,mul_one,mul_zero,piece,weightAt]

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
