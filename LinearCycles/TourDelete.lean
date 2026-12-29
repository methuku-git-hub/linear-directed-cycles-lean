module

public import LinearCycles.TourContact

/-! Remove every list hitting a fixed site of a nonconsecutive turn at a middle visit. Each original list is charged at most once in the deletion, even if several conflicts occur. -/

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
variable (b : s.Core) {o : b.words}

def conflict (i j : p.slots) (o : b.words) (v : V) :=
  p.apart j i ∧ v ∈ p.fixed j ∧ v ∈ b.sites.middle s.size D₂ ∧ Guards.visits b.sites v o

def lost (i j : p.slots) (o : b.words) (v : V) :=
  if p.conflict b i j o v then p.draws.weights b o else 0

def adjusted (i : p.slots) (o : b.words) :=
  if ∃ j v, p.conflict b i j o v then 0 else p.draws.weights b o

theorem lost_nn (i j : p.slots) (o : b.words) (v : V) : 0 ≤ p.lost b i j o v := by
  unfold lost
  split
  · exact p.draws.nonnegative _ _
  exact le_rfl

theorem adjusted_bounds (i : p.slots) (o : b.words) :
    0 ≤ p.adjusted b i o ∧ p.adjusted b i o ≤ p.draws.weights b o := by
  unfold adjusted
  split <;> simp [p.draws.nonnegative]

theorem no_conflict (ho : 0 < p.adjusted b i o) (hij : p.apart i j)
    (hv : v ∈ b.sites.middle s.size D₂) (hx : Guards.visits b.sites v o) : v ∉ p.fixed j := by
  intro hj
  rw [adjusted,ite_eq_left (show ∃ j v, p.conflict b i j o v from
    ⟨j,v,p.apart_symm hij,hj,hv,hx⟩)] at ho
  exact lt_irrefl _ ho

theorem list_loss (i : p.slots) (o : b.words) :
    p.draws.weights b o - p.adjusted b i o ≤ ∑ j, ∑ v, p.lost b i j o v := by
  unfold adjusted
  split
  next h =>
    obtain ⟨j,v,hv⟩ := h
    refine le_trans ?_ (single_le_sum
      (fun j _ => sum_nonneg fun v _ => p.lost_nn b i j o v) (mem_univ j))
    refine le_trans ?_ (single_le_sum (fun v _ => p.lost_nn b i j o v) (mem_univ v))
    rw [lost,ite_eq_left hv,sub_zero]
  rw [sub_self]
  exact sum_nonneg fun j _ => sum_nonneg fun v _ => p.lost_nn b i j o v

include he in
theorem paid_loss (l : s.Index (p.record i)) (j : p.slots) :
    (∑ v, ∑ o, p.lost (p.family i l) i j o v) ≤ 2 * p.contact j i := by
  by_cases ha : p.apart j i
  · rw [p.contact_eq ha,mul_sum]
    refine sum_le_sum fun v _ => ?_
    by_cases h : v ∈ p.fixed j ∧ v ∈ (p.family i l).sites.middle s.size D₂
    · have hl := (p.draws.individual he (p.original i) l).site v
      rw [max_eq_left ((p.family i l).sites.mem_middle.mp h.2).1] at hl
      refine le_trans ?_ (hl.trans (mul_le_mul_of_nonneg_left (p.paid l h.2 h.1) (by norm_num)))
      exact sum_le_sum fun o _ => by simp only [lost,conflict,ha,h.1,h.2,true_and,le_refl]
    have hn : ∀ o, ¬p.conflict (p.family i l) i j o v := fun _ ho => h ⟨ho.2.1,ho.2.2.1⟩
    simp only [lost,ite_eq_right (hn _),sum_const_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (p.costs.nn _ _) (p.costs.nn _ _))
  simp only [lost,conflict,ha,false_and,ite_false,sum_const_zero]
  exact mul_nonneg (by norm_num) (p.nonneg_contact _ _)

include he in
theorem deletion_bound (i : p.slots) (l : s.Index (p.record i)) :
    (∑ o, p.draws.weights (p.family i l) o) - (∑ o, p.adjusted (p.family i l) i o) <
      2 * orderCap s.size := by
  rw [← sum_sub_distrib]
  refine lt_of_le_of_lt (sum_le_sum (fun o _ => p.list_loss (p.family i l) i o)) ?_
  rw [sum_comm]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (p.total_contact i) (by norm_num : (0:ℝ)<2))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  exact p.paid_loss he l j

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
