module

public import LinearCycles.FamilyBonus

/-! Per-family joint estimate for the actual slots of a conditional core. The rate is half the common moment rate from before the graph was chosen. -/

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
include s ht' hv h hf hs hk hr

theorem CoreClass.gain_start : Starts F₀ (Stage.gained (h.sites N g) N D₂
    (w := gain ht e w g i j ω t U' z') (fun _ => (exp_pos _).le)) :=
  h.restricted_start s ht' hv hf hs (fun _ => Subset.rfl) hk hr (fun _ => (exp_pos _).le) (fun _ => le_rfl)

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω₁ : ι₁ → Type} {Ω₂ : ι₂ → Type} [∀ i, Fintype (Ω₁ i)] [∀ i, Fintype (Ω₂ i)]
    {P₁ : ∀ i, Law (Ω₁ i)} {P₂ : ∀ i, Law (Ω₂ i)} {ρ₁ δ₁ ρ₂ δ₂ : ℝ}
    {E₁ : Experiment P₁ V ρ₁ δ₁ N} {E₂ : Experiment P₂ V ρ₂ δ₂ N}
    {J₁ : ℕ → ι₁} {J₂ : ℕ → ι₂} {n₁ n₂ : ℕ} {x₁ : ∀ i, Ω₁ i} {x₂ : ∀ i, Ω₂ i}
    (s₁ : Stage E₁ p J₁ n₁ F₀ D₂) (s₂ : Stage E₂ p J₂ n₂ F₀ D₂)

theorem CoreClass.joint_moment (hl : LastScale p.radius N)
    (hx₁ : s₁.passed (h.gain_start s ht' hv hf hs hk hr g).ready x₁)
    (hx₂ : s₂.passed (s₁.after_ready (h.gain_start s ht' hv hf hs hk hr g) hx₁) x₂)
    (hS : S.card ≤ N^F₀) :
    (∑ o, s₁.finalMass s₂ (h.sites N g) x₁ x₂ o *
      exp (t/2*overlapSum (walkMetric ht e p w) ω U' z' (coreSlots p R i j) (coreMap ht e g o) +
        bonus N * ((visitsIn (coreSlots p R i j) (coreMap ht e g o) S).card:ℝ))) ≤
      4*(N:ℝ)^110 := by
  simp_rw [exp_add,← mul_assoc]
  exact s₁.family_bonus s₂ (h.prepared s hk hr g) hl (fun _ => (exp_pos _).le)
    (h.gain_start s ht' hv hf hs hk hr g) hx₁ hx₂ hS

end LinearCycles.Pieces
end
