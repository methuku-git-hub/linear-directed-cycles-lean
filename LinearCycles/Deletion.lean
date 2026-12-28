module

public import LinearCycles.DisjointTail

/-! The local deletion estimate. The larger event that is actually
tested has a support determined by the list of choices alone. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J : Type} (U : I → Finset J)
variable [Fintype I] [Fintype J]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (S : I → Finset ι)
variable (b : I → (∀ i, Ω i) → ℝ) (r : J → ℝ)

def risk (u c : ℝ) (x : ∀ i, Ω i) :=
  large U (fun i => amount U r i * b i x) u c

def neighborhood :=
  (univ.filter fun i => amount U r i ≠ 0).biUnion S

omit [Fintype J] [Fintype ι] [∀ i, Fintype (Ω i)] in
theorem risk_local (hd : ∀ i, Depends (S i) (b i)) (u c : ℝ) (x y : ∀ i, Ω i)
    (he : Agree (neighborhood U S r) x y) : risk U b r u c x ↔ risk U b r u c y := by
  have h : (fun i => amount U r i * b i x) = (fun i => amount U r i * b i y) := by
    funext i
    by_cases ha : amount U r i = 0
    · simp [ha]
    rw [hd i x y fun j hj => he j
      (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,hj⟩)]
  unfold risk; rw [h]

omit [Fintype I] [Fintype J] in
theorem price_mean (i : I) :
    (independent P).mean (fun x => amount U r i * b i x) =
      amount U r i * (independent P).mean (b i) := Law.scale _ _ _

theorem risk_prob (hn : ∀ i x, 0 ≤ b i x)
    (hd : ∀ i, Depends (S i) (b i))
    (hi : ∀ i j, Disjoint (U i) (U j) → Disjoint (S i) (S j))
    (hr : ∀ j, 0 ≤ r j) {u c : ℝ} (hu : 0 < u) (hc : 0 < c)
    (he : (∑ j, r j * through U (fun i => (independent P).mean (b i)) j) ≤ u/10) :
    (independent P).prob (risk U b r u c) ≤ exp (-(u/(2*c))) := by
  refine disjoint_tail U P S (fun i x => amount U r i * b i x)
    (fun i x => mul_nonneg (sum_nonneg (fun j _ => hr j)) (hn i x))
    (fun i x y e => congrArg (amount U r i * ·) (hd i x y e)) hi hu hc ?_
  rw [exchange] at he
  simpa only [price_mean] using he

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem risk_of_feasible (hr : ∀ j, 0 ≤ r j) {k ρ u : ℝ} (hk : 0 < k) (hp : 0 < ρ)
    (hm : ∀ i, ((U i).card : ℝ) ≤ k) (ht : ∀ j, r j ≤ ρ)
    {x : ∀ i, Ω i} {a : I → ℝ} (ha : Feasible U (fun i => b i x) a)
    (hs : u ≤ ∑ j, r j * through U a j) : risk U b r u (k^2*ρ) x := by
  have hn (i : I) : 0 ≤ amount U r i := sum_nonneg fun j _ => hr j
  rw [exchange] at hs
  exact ⟨fun i => amount U r i * a i,
    fun i => mul_nonneg (hn i) (ha.pos i),
    fun i => mul_le_mul_of_nonneg_left (ha.bound i) (hn i),
    charge U r ha hk.le hp.le hm ht,hs⟩

theorem deletion_bound (hn : ∀ i x, 0 ≤ b i x)
    (hd : ∀ i, Depends (S i) (b i))
    (hi : ∀ i j, Disjoint (U i) (U j) → Disjoint (S i) (S j))
    (hr : ∀ j, 0 ≤ r j) {k ρ u : ℝ} (hk : 0 < k) (hp : 0 < ρ)
    (hm : ∀ i, ((U i).card : ℝ) ≤ k) (ht : ∀ j, r j ≤ ρ)
    (hu : 0 < u)
    (he : (∑ j, r j * through U (fun i => (independent P).mean (b i)) j) ≤ u/10) :
    (independent P).prob (fun x => ∃ a, Feasible U (fun i => b i x) a ∧
      u ≤ ∑ j, r j * through U a j) ≤ exp (-(u/(2*(k^2*ρ)))) := by
  refine le_trans ?_ (risk_prob U P S b r hn hd hi hr hu (by positivity : 0 < k^2*ρ) he)
  apply Law.mono
  intro x
  split
  next h =>
    obtain ⟨a,ha,hs⟩ := h
    rw [ite_eq_left (risk_of_feasible U b r hr hk hp hm ht ha hs)]
  split <;> norm_num

end LinearCycles.Allocation
end
