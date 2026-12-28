module

public import LinearCycles.GuardInitial
public import LinearCycles.GuardPass

/-! Discharge the starting bounds for cores selected from the terminal walk, including arbitrary further restrictions by observables dominated by the overlap exponential. -/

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
include s ht' hv h hf hs hy hl

theorem CoreClass.starts (hk : Sites.Scale (p.radius+3) D₂ N) (hr : R ≤ N) :
    Starts F₀ (beginPrices (h.sites N g) Y₀ N hw) := by
  have hc : (h.sites N g).slots.card ≤ N^2 := by
    exact_mod_cast hk.slots (h.prepared s hk hr g).count
  exact ⟨hc,hy,h.all_initial s ht' hv hf hs hy hw hl,
    fun _ hp => h.initial_marked s ht' hv hf hs hy hw hl hp⟩

omit s ht' hv h hf hs hy hl in
theorem gain_one (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (g : Aut X)
    (i j : ℕ) (ω : ℝ) (ht₀ : 0 ≤ t) (U : Finset I') (z : I' → V) (o : CutWord X p R c) :
    1 ≤ gain ht e w g i j ω t U z o :=
  one_le_exp_iff.mpr (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => softHits_nn _ _ _ _ _))

omit hl in
theorem CoreClass.restricted_start (hk : Sites.Scale (p.radius+3) D₂ N) (hr : R ≤ N)
    {f : CutWord X p R c → ℝ} (hn : ∀ o, 0 ≤ f o)
    (hm : ∀ o, f o ≤ gain ht e w g i j ω t U' z' o) :
    Starts F₀ (beginPrices (h.sites N g) Y₀ N (w := fun o => (h.sites N g).start N D₂ o * f o)
      (fun o => mul_nonneg ((h.sites N g).start_le _ _ o).1 (hn o))) :=
  h.starts s ht' hv hf hs hy _ (fun o => mul_le_mul
    ((h.sites N g).start_le _ _ o).2 (hm o) (hn o) ((h.sites N g).law.nonneg _)) hk hr

end LinearCycles.Pieces
end
