module

public import LinearCycles.StrongCurrent
public import LinearCycles.RootWindow

/-! Uniform bounds for one conditional family through a strong root. A test may also specify a second visit or carry the exponential of the overlap. -/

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
    (hs : MarkScale α p.radius u C F₀ N)
    (hk : Sites.Scale (p.radius+3) D₂ N) (hr : R ≤ N) (g : Aut X)
variable {d₁ J₀ : ℕ} {f₁ : CutWord X p R c → ℝ}
    (hroot : (h.sites N g).strong N d₁ v)
    (hn : ∀ o, 0 ≤ f₁ o)
    (hm : ∀ o, f₁ o ≤ throughSite (coreSlots p R i j) (coreMap ht e g o) v *
      gain ht e w g i j ω t U' z' o)
include s ht' hv h hf hs hk hr hroot hm

theorem CoreClass.strong_start :
    StrongStart F₀ d₁ (rootedPrices (h.sites N g) (rooted (h.sites N g) v N) N D₂ hn) := by
  refine ⟨h.restricted_start s ht' hv hf hs (rooted_sub _ _ _) hk hr hn (fun o => ?_),
    root_zero hs.one hroot (h.gain_energy s ht' hv hf N g) hn hm _ _ _⟩
  exact (hm o).trans (mul_le_of_le_one_left (exp_pos _).le (throughSite_unit _ _ _).2)

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω₁ : ι₁ → Type} {Ω₂ : ι₂ → Type} [∀ i, Fintype (Ω₁ i)] [∀ i, Fintype (Ω₂ i)]
    {P₁ : ∀ i, Law (Ω₁ i)} {P₂ : ∀ i, Law (Ω₂ i)} {ρ₁ δ₁ ρ₂ δ₂ : ℝ}
    {E₁ : Experiment P₁ V ρ₁ δ₁ N} {E₂ : Experiment P₂ V ρ₂ δ₂ N}
    {J₁ : ℕ → ι₁} {J₂ : ℕ → ι₂} {n₁ n₂ : ℕ} {x₁ : ∀ i, Ω₁ i} {x₂ : ∀ i, Ω₂ i}
    (s₁ : Stage E₁ p J₁ n₁ F₀ D₂) (s₂ : Stage E₂ p J₂ n₂ F₀ D₂)

variable (he : Exponents J₀ d₁ D₂ F₀)
    (hx₁ : s₁.passed (h.strong_start s ht' hv hf hs hk hr g hroot hn hm).toStarts.ready x₁)
include he hx₁

theorem CoreClass.strong_before (ha : a ≤ n₁) (M₀ : Finset (Place p × V)) :
    Stage.current E₁ J₁ a F₀
      (rootedPrices (h.sites N g) (rooted (h.sites N g) v N) N D₂ hn) x₁ M₀ ≤ strongCost N d₁ :=
  s₁.first_strong he (h.strong_start s ht' hv hf hs hk hr g hroot hn hm) hx₁ ha M₀

theorem CoreClass.strong_after
    (hx₂ : s₂.passed (s₁.after_ready
      (h.strong_start s ht' hv hf hs hk hr g hroot hn hm).toStarts hx₁) x₂)
    (ha : a ≤ n₂) (M₀ : Finset (Place p × V)) :
    Stage.current E₂ J₂ a F₀ (s₁.after
      (rootedPrices (h.sites N g) (rooted (h.sites N g) v N) N D₂ hn) x₁) x₂ M₀ ≤ strongCost N d₁ :=
  s₁.second_strong s₂ he (h.strong_start s ht' hv hf hs hk hr g hroot hn hm) hx₁ hx₂ ha M₀

end LinearCycles.Pieces
end
