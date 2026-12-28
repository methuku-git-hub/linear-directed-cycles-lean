module

public import LinearCycles.SpliceMixture

/-! A dyadic tag above the splice threshold is present in the truncated law. Its insertion cost fits together with the density cost of every sufficiently short intervening walk. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {H L b d z m : ℕ} {p : Plan}

theorem next_dyadic (hd : 1 ≤ d) : ∃ i ≤ d, d < 2^i ∧ 2^i ≤ 2*d := by
  have hh : ∃ i : ℕ, d < 2^i := ⟨d,Nat.lt_two_pow_self⟩
  refine ⟨Nat.find hh,Nat.find_min' hh Nat.lt_two_pow_self,Nat.find_spec hh,?_⟩
  have hp : 0 < Nat.find hh := by
    have he := Nat.find_spec hh
    by_contra! hn
    rw [show Nat.find hh = 0 by omega,pow_zero] at he
    omega
  have hl := Nat.le_of_not_gt (Nat.find_min hh (by omega : Nat.find hh-1 < Nat.find hh))
  exact le_trans (le_of_eq (by rw [← pow_succ',Nat.sub_add_cancel hp]))
    (Nat.mul_le_mul_left 2 hl)

def seamFloor (b t : ℕ) := cutRoot (20*b) t
def shortWindow (b C t : ℕ) := cutRoot (C+3) (seamFloor b t)

theorem floor_le (hb : 1 ≤ b) : seamFloor b t ≤ t := by
  have hh : (seamFloor b t)^(20*b) ≤ t := root_le (by omega)
  exact le_trans (Nat.le_self_pow (by omega) _) hh

theorem choose_seam (hl : p.sizes = levels H L) (he : p.power = b) (hb : 1 ≤ b)
    (ht : t ≤ L) (hh : H ≤ seamFloor b t) (hd : 2 ≤ seamFloor b t) :
    ∃ J : p.sizes, seamFloor b t < J.val ∧
      (seamFloor b t:ℝ)*(joinCost p J)^2 ≤ t := by
  let d := seamFloor b t
  obtain ⟨i,hi,hj,hu⟩ := next_dyadic (by omega : 1 ≤ d)
  have hi' : 2^i ∈ p.sizes := by
    rw [hl,level_iff]
    exact ⟨hh.trans_lt hj,i,hi.trans ((floor_le hb).trans ht),rfl⟩
  refine ⟨⟨2^i,hi'⟩,hj,?_⟩
  have hm : 2^i ≤ d^2 := hu.trans (by unfold d; nlinarith)
  have hn : d*((2^i)^b)^2 ≤ t := by
    refine le_trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.pow_le_pow_left hm b) 2)) ?_
    rw [← pow_mul,← pow_mul,← pow_succ']
    exact (Nat.pow_le_pow_right (by omega : 1 ≤ d)
      (by omega : 2*(b*2)+1 ≤ 20*b)).trans (root_le (by omega))
  unfold joinCost
  rw [he]
  exact_mod_cast hn

theorem short_price (hz : 8 ≤ shortWindow b C t) (hm : m ≤ shortWindow b C t) :
    ∑ _i ∈ range m, 8*(m:ℝ)^(C+1) ≤ seamFloor b t := by
  let z := shortWindow b C t
  have hh : z^(C+3) ≤ seamFloor b t := root_le (by omega)
  have hn : m*(8*m^(C+1)) ≤ z^(C+3) := by
    calc
      _ ≤ z*(z*z^(C+1)) := Nat.mul_le_mul hm (Nat.mul_le_mul hz (Nat.pow_le_pow_left hm _))
      _ = _ := by rw [← pow_succ',← pow_succ']
  rw [sum_const,card_range,nsmul_eq_mul]
  exact_mod_cast hn.trans hh

end LinearCycles.Pieces
end
