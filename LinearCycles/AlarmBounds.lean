module

public import LinearCycles.AlarmFamily

/-! Local lemma input for the entire witness family. Success precludes large deletion losses for every feasible allocation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (a : Slack K Q k)
variable (C : Rules ↥L (fun _ : ↥L => Bool))
  (hread : C.reads id) (hcost : ∀ i, C.expected (bids L hr) i ≤ r⁻¹/10^6)
open Region
variable {Z : Type} [Fintype Z] {J : Z → Finset E} {t : Z → ℝ} {R ℓ : ℝ}
  {u : ℕ} {X : Digraph V}
  (hc : CountData (adjacent src dst) J t d R ℓ)
variable [Fintype V]
variable (hv : ∀ v, ((around X (100*(2*u)) v).card:ℝ) ≤ exp (2*ℓ))
  (hf : ∀ z, (fiber src dst true z).card ≤ d)
  (hs : ∀ x, ReachWithin (undirected X) (6*u) (src x) (dst x))
  (hd : RangeBound X u dst C)

include g he hread hcost a hc hs hd hv hf in
theorem alarm_bounds :
    (alarms C src dst J t D K k m₀).Bounds (bids L hr) X (2*u) (station dst) (9+3*R) Q := by
  refine ⟨fun i => card_pos.mpr (hc.tag_pos i),fun i => card_image_le,?_,
    hc.count_close C hv hf m₀ K D k,?_⟩
  · intro i x y _ _ hi
    exact witness_local C g.valid hs hread hd hi
  intro i
  rw [neg_mul]
  exact g.witness_tail hr he a C hread hcost (hc.tag_pos i) i.property.2.2

omit [Fintype V] in
theorem alarm_pass {s : C.Id → ℝ} (hk : 0 < k) (hd : C.rank k)
    (hw : Feasible C.uses (fun i => C.fee i z) s)
    (ha : (alarms C src dst J t D K k m₀).pass z) :
    ∀ l U, Witness src dst J t D l U → ¬alarm m₀ (offers L z) (blocked C s) K U :=
  fun l U hu h => ha ⟨(l,U),hu⟩ (fail_of_alarm C hk hd hw h)

end LinearCycles.Cascade
end
