module

public import LinearCycles.GuardPositions

/-! Initial sums for every individual test dominated by the overlap exponential. The marks may be restricted further by an outcome-dependent set of eligible slots. -/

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
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}
variable {offset : I → ℕ} {a₄ : I}
variable {qL qR : ℝ}
variable {θ : ℝ} {I' : Type} {U' : Finset I'} {z' : I' → V}
variable {Y : TransCut X p R c → Finset (Place p)}
open Filter
variable {F₀ : ℕ} {I₀ : ℝ}
open Guards
variable {D₂ : ℕ} {B₀ : Finset (Place p × V)}
variable {Y₀ : CutWord X p R c → Finset (Place p)}
variable {w₀ : CutWord X p R c → ℝ}

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (ht' : MomentRate α B ω u C t) (hv : LinearVisits (walkMetric ht e p w) U' z' B)
    (h : CoreClass ht e p R c w C n (i,j) A) (hf : FitsCore R c (i,j))
    (hs : MarkScale α p.radius u C F₀ N) (hy : ∀ o, Y₀ o ⊆ (h.sites N g).deep)
    (hw : ∀ o, 0 ≤ w₀ o)
    (hl : ∀ o, w₀ o ≤ (h.sites N g).law.mass o * gain ht e w g i j ω t U' z' o)
include s ht' hv h hf

theorem CoreClass.gain_energy (N : ℕ) (g : Aut X) :
    (h.sites N g).law.mean (fun o => (gain ht e w g i j ω t U' z' o)^2) ≤ 12 := by
  simp only [CoreClass.sites,classLaw_mean]
  refine le_trans (class_mono ?_) (h.overlap_moment s ht' hv hf g)
  intro o _
  rw [gain,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

include hl in
theorem CoreClass.initial_sum : ∑ o, w₀ o ≤ 12 := by
  have he := h.gain_energy s ht' hv hf N g
  refine le_trans (sum_le_sum fun o _ => (hl o).trans
    (mul_le_mul_of_nonneg_left ?_ ((h.sites N g).law.nonneg o))) he
  have hn : 0 ≤ overlapSum (walkMetric ht e p w) ω U' z' (coreSlots p R i j) (coreMap ht e g o) :=
    sum_nonneg fun _ _ => softHits_nn _ _ _ _ _
  exact le_self_pow₀ (one_le_exp_iff.mpr (mul_nonneg (by linarith [ht'.pos]) hn)) (by decide)

include hs hy hl
theorem CoreClass.initial_marked (hp : 1 ≤ B₀.card) :
    markFactor N F₀^B₀.card * ∑ o, (beginPrices (h.sites N g) Y₀ N hw o).value B₀ ≤
      Sites.cutoff N (10*F₀) := by
  by_cases he : ∃ o, (guardSlots (h.sites N g) Y₀ o).valid (Guards.spacing N) B₀
  · obtain ⟨o,ho⟩ := he
    have hh := h.positive_level s ht' hv hs le_rfl (h.guard_apart ho) hp hf
      (fun m => m.1.2) Prod.snd g (h.guard_deep hy ho)
    have hu := sum_le_sum fun a (_ : a ∈ univ) => h.valid_weight (B₀ := B₀) (Y₀ := Y₀) hw hl a
    refine (mul_le_mul_of_nonneg_left hu (by unfold markFactor; positivity :
      0 ≤ markFactor N F₀^B₀.card)).trans ?_
    change markFactor N F₀^B₀.card * (h.sites N g).law.mean (fun a =>
      assignment ht e g B₀ a * gain ht e w g i j ω t U' z' a) ≤ _
    simp only [CoreClass.sites,classLaw_mean]
    exact hh
  push Not at he
  simp only [beginPrices,Prices.initial,ite_eq_right (he _),sum_const_zero,mul_zero]
  unfold Sites.cutoff
  positivity

theorem CoreClass.all_initial (B₀ : Finset (Place p × V)) :
    markFactor N F₀^B₀.card * ∑ o, (beginPrices (h.sites N g) Y₀ N hw o).value B₀ ≤ 12 := by
  rcases B₀.eq_empty_or_nonempty with rfl|hp
  · simp only [begin_empty,card_empty,pow_zero,one_mul]
    exact h.initial_sum s ht' hv hf hl
  refine (h.initial_marked s ht' hv hf hs hy hw hl (card_pos.mpr hp)).trans ?_
  exact (inv_le_one_of_one_le₀ (one_le_pow₀ hs.one)).trans (by norm_num)

end LinearCycles.Pieces
end
