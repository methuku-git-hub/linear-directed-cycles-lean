module

public import LinearCycles.PairVisits

/-! Bounds for arbitrary subsets of the retained slots, with or without multiplicity. They apply even when the choice of subset depends on the initial cut and on the translated walk. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}
open Tests
variable {a₁ : Place p} {z₀' : TransCut X p R c}
variable {Y : TransCut X p R c → Finset (Place p)} {z₂ : V}

def throughSite (U : Finset I) (z : I → V) (v : V) : ℝ := if ∃ a ∈ U, z a = v then 1 else 0

omit [Fintype V] in
theorem throughSite_unit (U : Finset I) (z : I → V) (v : V) :
    0 ≤ throughSite U z v ∧ throughSite U z v ≤ 1 := by
  unfold throughSite
  split <;> norm_num

omit [Fintype V] in
theorem throughSite_le (U : Finset I) (z : I → V) (v : V) :
    throughSite U z v ≤ siteVisits U z v := by
  unfold throughSite
  split
  next he =>
    obtain ⟨a,ha,hv⟩ := he
    refine le_trans ?_ (single_le_sum (f := fun a => atVertex v (z a))
      (fun _ _ => (atVertex_unit _ _).1) ha)
    simp [atVertex,hv]
  exact siteVisits_nn _ _ _

variable (s : Selected ht e p α ε H C u L b₀ w R) (hc : c.fits R)
    (ht' : 0 ≤ t) (hd : best (walkMetric ht e p w) v v' ≤ exp (-t))
    (hy : ∀ o, Y o ⊆ coreSlots p R 1 0)
include s hc ht' hd hy

theorem Selected.stationary_pairs :
    (stationLaw ht e p R c w).mean (fun o =>
      siteVisits (Y o) (stationSlots ht e o) v * siteVisits (Y o) (stationSlots ht e o) v') ≤
      spreadConstant u (u^60) C α * ((R:ℝ) / Fintype.card V) * exp (-(spreadRate α C * t)) := by
  let _ : Nonempty V := ⟨e⟩
  have hx : 0 < (Fintype.card V:ℝ) := by positivity
  rw [← s.plan.radius,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀' hx]
  refine le_trans ?_ (s.pair_visits hc ht' hd)
  exact mul_le_mul_of_nonneg_left (Law.mono _ fun o => mul_le_mul
    (siteVisits_mono (hy o) _ v) (siteVisits_mono (hy o) _ v')
    (siteVisits_nn _ _ _) (siteVisits_nn _ _ _)) hx.le

theorem Selected.stationary_sites :
    (stationLaw ht e p R c w).mean (fun o =>
      throughSite (Y o) (stationSlots ht e o) v * throughSite (Y o) (stationSlots ht e o) v') ≤
      spreadConstant u (u^60) C α * ((R:ℝ) / Fintype.card V) * exp (-(spreadRate α C * t)) :=
  le_trans (Law.mono _ fun _ => mul_le_mul (throughSite_le _ _ _) (throughSite_le _ _ _)
    (throughSite_unit _ _ _).1 (siteVisits_nn _ _ _)) (s.stationary_pairs hc ht' hd hy)

end LinearCycles.Pieces
end
