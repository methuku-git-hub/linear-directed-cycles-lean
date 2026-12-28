module

public import LinearCycles.PoolLevel

/-! The positive marking estimates over all exterior classes retain the full inverse order. A single admissible list certifies the required separation, and when there is none the average vanishes. -/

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
variable {Λ : Finset ((ℕ × ℕ) × Finset (CutWord X p R c))}
variable {C₀ : Aut X → Λ → ℝ} {G₀ : TransCut X p R c → ℝ}
variable {f₀ : Aut X → Λ → CutWord X p R c → ℝ}
namespace CoreFamily
variable (h : CoreFamily ht e p R c w C n Λ) (hf : ∀ z : Λ, FitsCore R c z.val.1)
    (s : Selected ht e p α ε H C u L b₀ w R)

theorem unused_marks (h₀ : ∀ g (z : Λ) o, ¬ (h.block z).validRoot N g v B₀ o) :
    h.rootMean N D₂ v B₀ f₀ = 0 := by
  have hh (g : Aut X) (z : Λ) : (h.block z).rootSum N D₂ g v B₀ (f₀ g z) = 0 := by
    simp only [CoreClass.rootSum,ite_eq_right (h₀ g z _),sum_const_zero]
  simp only [rootMean,exteriorMean,hh,mul_zero,sum_const_zero,Law.mean_const]

theorem prescribed (ha : ∃ g, ∃ z : Λ, ∃ o, (h.block z).validRoot N g v B₀ o) :
    Apart B₀ (fun m => m.1.1) (Guards.spacing N) ∧ ∀ m ∈ B₀, m.1.1 < R := by
  obtain ⟨g,z,o,ha⟩ := ha
  refine ⟨ha.2,fun m hm => ?_⟩
  have hu := (h.block z).guard_deep (rooted_sub ((h.block z).sites N g) v N) ha m hm
  omega

variable (ht' : MomentRate α B ω u C t) (hv : LinearVisits (walkMetric ht e p w) U' z' B)
    (hh : ∀ g z o, f₀ g z o ≤
      throughSite (coreSlots p R z.val.1.1 z.val.1.2) (coreMap ht e g o) v *
      gain ht e w g z.val.1.1 z.val.1.2 ω t U' z' o)

include hf s ht' hv hh
theorem positive_mean (hc : c.left < R) (hr : 4*(p.radius+3)^2 ≤ R)
    (hs : MarkScale α p.radius u C F₀ N) (hr' : R ≤ N) (hl : 1 ≤ B₀.card) :
    markFactor N F₀^B₀.card * (Fintype.card V * h.rootMean N D₂ v B₀ f₀) ≤
      Sites.cutoff N (10*F₀) := by
  by_cases ha : ∃ g, ∃ z : Λ, ∃ o, (h.block z).validRoot N g v B₀ o
  · obtain ⟨he,hp⟩ := h.prescribed ha
    have hu := s.rooted_level ht' hv hs (by unfold Guards.spacing; omega : deepWidth N ≤ Guards.spacing N)
      he hl hc hr hr' v (Y := fun _ => coreSlots p R 1 0) (fun _ => Subset.rfl)
      (fun m => m.1.2) Prod.snd hp
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.marked_mean hf ht' hh) (Nat.cast_nonneg _))
      (by unfold markFactor; positivity)) hu
  push Not at ha
  rw [h.unused_marks ha,mul_zero,mul_zero]
  unfold Sites.cutoff
  positivity

end CoreFamily

end LinearCycles.Pieces
end
