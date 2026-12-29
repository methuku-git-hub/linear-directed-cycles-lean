module

public import LinearCycles.PairPrice

/-! All long constituent lengths satisfy the lower threshold required for stationary moments, once the common scale is large in terms of the fixed radius. The test budgets use that same common scale. -/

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
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
variable {r : ℝ} (hf : ∀ b o, 0 ≤ f b o)
open Filter

structure CoreScale (α : ℝ) (r u C D₂ F₀ N : ℕ) : Prop where
  marks : MarkScale α r u C F₀ N
  sites : Sites.Scale (r+3) D₂ N
  last : LastScale r N
  length : (4:ℝ)*((r:ℝ)+3)^2 ≤ (N:ℝ)^((1:ℝ)/1000)

theorem core_scale (ha : 0 < α) (r u C F₀ : ℕ) (hd : 2 ≤ D₂) :
    ∀ᶠ N in atTop, CoreScale α r u C D₂ F₀ N := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [mark_scale ha r u C F₀,Sites.scale_eventually (r+3) hd,last_scale r,
    h.eventually (eventually_ge_atTop ((4:ℝ)*((r:ℝ)+3)^2))] with N hm hs hl hh
  exact ⟨hm,hs,hl,hh⟩

abbrev Ready (s : Selection ht e α ε C B u) (D₂ F₀ : ℕ) :=
  CoreScale α s.p.radius u C D₂ F₀ s.size

theorem Ready.ample (a : s.Ready D₂ F₀) {i : s.Length} (h : s.long (len i.val)) :
    4*(s.p.radius+3)^2 ≤ len i.val := by
  exact_mod_cast a.length.trans h

def Core.bonus (b : s.Core) (ω t : ℝ) (U : Finset I) (z : I → V) (o : b.words) :=
  gain ht e s.w b.frame b.left b.right ω t U z o

def expTest (v : V) (ω t : ℝ) (U : Finset I) (z : I → V) (b : s.Core) (o : b.words) :=
  b.hit v o * b.bonus ω t U z o

theorem expTest_nn (v : V) (ω t : ℝ) (U : Finset I) (z : I → V) (b : s.Core) (o : b.words) :
    0 ≤ expTest v ω t U z b o := mul_nonneg (b.hit_unit _ _).1 (exp_pos _).le

theorem pair_le_exp (ht' : 0 ≤ t) (v v' : V) (ω : ℝ) (U : Finset I) (z : I → V)
    (b : s.Core) (o : b.words) :
    pairTest v v' b o ≤ expTest v ω t U z b o := by
  refine mul_le_mul_of_nonneg_left ((b.hit_unit v' o).2.trans ?_) (b.hit_unit _ _).1
  exact one_le_exp_iff.mpr (mul_nonneg (by positivity : 0 ≤ t/2)
    (sum_nonneg fun _ _ => softHits_nn _ _ _ _ _))

end Selection

end LinearCycles.Pieces
end
