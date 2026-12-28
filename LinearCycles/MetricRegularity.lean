module

public import LinearCycles.BestRoute

/-! Reversal, equivariance and a length-independent perturbation estimate
for the exponentiated shortest-path distance. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Geometry
open DirectedCycles Finset Real
open scoped Classical

variable {V : Type} {X : Digraph V} {K L : Kernel V} {x y z : V} {p q : ℝ}

theorem Route.map {W : Type} {A : Kernel W} (h : Route K x y p)
    (g : V → W) (he : ∀ a b, A (g a) (g b) = K a b) :
    Route A (g x) (g y) p := by
  induction h with
  | nil => exact .nil _
  | @step x y z p _ ih => rw [← he]; exact ih.step

theorem best_map (hk : Light K) (g : V ≃ V) (he : ∀ a b, K (g a) (g b) = K a b)
    (a b : V) : best K (g a) (g b) = best K a b := by
  apply le_antisymm
  · apply best_le
    intro p hp
    have h := hp.map (A := K) g.symm (fun x y => by simpa using (he (g.symm x) (g.symm y)).symm)
    simpa using h.bound hk
  exact best_le fun _ h => (h.map (A := K) g he).bound hk

theorem reverse_le (hk : Light K) (hs : ∀ a b, K a b = K b a) (x y : V) :
    best K x y ≤ best K y x := by
  apply best_le
  intro p hp
  induction hp with
  | nil => exact (hk.self _).ge
  | @step a b c p _ ih =>
    rw [mul_comm,hs a b]
    exact (mul_le_mul ih (hk.edge _ _) (hk.nonneg _ _) (hk.positive _ _)).trans (hk.triangle _ _ _)

theorem best_symm (hk : Light K) (hs : ∀ a b, K a b = K b a) (x y : V) :
    best K x y = best K y x :=
  le_antisymm (reverse_le hk hs _ _) (reverse_le hk hs _ _)

theorem best_change (hk : Light K) (hl : Light L) {d : ℝ} (hd : 0 ≤ d)
    (he : ∀ a b, K a b ≤ L a b + d) (x y : V) :
    best K x y ≤ best L x y + 2*d := by
  apply best_le
  intro p hp
  induction hp with
  | nil => rw [hl.self]; linarith
  | @step a b c p h ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih (hk.nonneg a b)
    have h₂ := mul_le_mul_of_nonneg_right (he a b) (hl.positive b c)
    nlinarith [hl.first a b c,mul_le_mul_of_nonneg_left (hl.one b c) hd,
      mul_le_mul_of_nonneg_right (hk.small a b) hd]

open Filter Topology

theorem continuous_best [Fintype V] {W : Type} [TopologicalSpace W] {s : Set W}
    {A : W → Kernel V} (h : ∀ w ∈ s, Light (A w))
    (hc : ∀ a b, ContinuousOn (fun w => A w a b) s) (x y : V) :
    ContinuousOn (fun w => best (A w) x y) s := by
  intro w hw
  apply Metric.tendsto_nhds.mpr
  intro d hd
  have he : ∀ᶠ v in 𝓝[s] w, ∀ a b, |A v a b - A w a b| < d/3 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hc a b w hw) (d/3) (by positivity)
  filter_upwards [he,self_mem_nhdsWithin] with v hv hs
  rw [Real.dist_eq,abs_lt]
  have h₁ := best_change (h w hw) (h v hs) (d := d/3) (by positivity)
    (fun a b => by linarith [(abs_lt.mp (hv a b)).1]) x y
  have h₂ := best_change (h v hs) (h w hw) (d := d/3) (by positivity)
    (fun a b => by linarith [(abs_lt.mp (hv a b)).2]) x y
  constructor <;> linarith

end LinearCycles.Geometry
end
