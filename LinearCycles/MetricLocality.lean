module

public import LinearCycles.SupportedLetters

/-! The metric ball of integral radius t lies in the underlying ball of
radius t times the slot count. No lower bound on a nonzero orbit probability is needed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable {ht : VertexTransitive X} {P : Law T} {a : Letter X T}
variable {x : List (Letter X T)} {i j n : ℕ}
open Geometry

variable (hq : q ∈ domain (Edge X))
include hq

theorem across_word (hx : Supported ht e r P q x) (hi : i < r+3) (hj : j < r+3) :
    ReachWithin (undirected X) (x.length*(r+3)) (initial e r i x) (finalAt ht e r j x) := by
  induction x generalizing i with
  | nil => exact .refl _ _
  | cons a x ih =>
    have ha := support_head hx
    cases x with
    | nil =>
      rw [List.length_singleton,one_mul]
      exact within_piece hq ha hi hj
    | cons b y =>
      have hv := ih (support_tail hx) (by omega : 0 < r+3)
      have hu := translate (step ht e a) hv
      rw [List.length_cons,add_mul,one_mul,add_comm,final_cons _ _ _ _ _ (by simp)]
      exact (from_slot hq ha hi).trans hu

theorem endpoint_range (hx : Supported ht e r P q x) :
    ReachWithin X (x.length*(r+1)) e (endpoint ht e x) := by
  induction x with
  | nil => simp [endpoint,frame]; exact .refl _ _
  | cons a x ih =>
    have hh := slot_forward hq (support_head hx) (Nat.zero_le (r+1))
    rw [slot_end ht hq (support_head hx),Nat.sub_zero,← step_root ht e] at hh
    have he := (reachWithin_invariant X (automorphismGroup_invariant X) (step ht e a) _ _ _).mpr
      (ih (support_tail hx))
    rw [List.length_cons,add_mul,one_mul,add_comm,endpoint,frame_cons,mul_smul]
    exact hh.trans he

variable (ht : VertexTransitive X) (e : V) (r N : ℕ) (P : Law T)

theorem sampled_local (i : Slots N (r+3)) (a b : V)
    (hh : sampled ht e r N P q i a b ≠ 0) :
    ReachWithin (undirected X) (gap i*(r+3)) a b := by
  obtain ⟨g,z,hz,rfl,rfl⟩ := stationary_support hh
  have hr := across_word hq (raw_support hz) i.2.1.isLt i.2.2.isLt
  rw [List.length_ofFn] at hr
  exact translate g hr

theorem local_metric {t : ℕ} {v w : V}
    (he : Real.exp (-(t:ℝ)) ≤ best (metricEdges ht e r N P q) v w) :
    ReachWithin (undirected X) (t*(r+3)) v w :=
  near_reach (price_cheap N (r+3) (by omega)) (sampled_st ht e r N P q)
    (sampled_local hq ht e r N P) he

end LinearCycles.Pieces
end
