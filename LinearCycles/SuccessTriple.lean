module

public import LinearCycles.FoundPrior

/-! Bound the successful predecessor branch on the support of three independent retained words. Every predecessor is counted with the actual, possibly adaptive, list. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}

variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}
variable {K₁ K₂ : Kernel V} {q₀ : ℕ} {o v₀ y₀ : V}
variable {J : p.sizes} {z' : List (Letters X p)}

theorem triple_support {A₁ : Charge X p} (hf : ∀ x r y, x.length = l → r.length = m → y.length = k →
    D.Possible x → D.Possible r → D.Possible y → A₀ i x r y ≤ A₁ i x r y) :
    triple D l m k A₀ i ≤ triple D l m k A₁ i :=
  D.kept_support fun x hx p₁ => D.kept_support fun r hr p₂ => D.kept_support fun y hy p₃ =>
    hf x r y hx hr hy p₁ p₂ p₃

def successful (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (R t : ℕ) (U : V → Finset V) : GuessCost X p :=
  fun g i x r y => if intact ht e p w J x r y ∧ successAt ht e p w J R t i x r y then
    hitList ht e g U x (r++y) else 0

theorem successful_nn (g : Aut X) (i : ℕ) (x r y : List (Letters X p)) :
    0 ≤ successful ht e p w J R t U g i x r y := by
  unfold successful
  split
  · exact inList_nn _ _ _
  exact le_rfl

theorem Selected.success_triple (s : Selected ht e p α ε H C u L b w R)
    (ht' : 100 ≤ (t:ℝ)) (hp : 0 < J.val)
    (hs : (powers t).short R) (j : Fin ((powers t).right+1))
    (hi : i ≤ (powers t).left) (hi' : t^2 ≤ i) (hm : m ≤ t)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (g : Aut X) :
    triple (model ht e p w) (i+1-m) m (R-j.val-(i+1)) (successful ht e p w J R t U g) i ≤
        (R:ℝ)*(8*exp (-(t:ℝ)^19)*d) := by
  have hd := (Nat.cast_nonneg _).trans (hu e)
  have hx : i+1 < R-j.val := (s.long_cut hs j hi).1
  have hm' : m ≤ i := hm.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) t).trans hi')
  have hn : t^100 ≤ (powers t).anchor R-(i+1) := by
    change (powers t).left ≤ _
    unfold Window.short at hs
    unfold Window.anchor
    omega
  have hy : (powers t).anchor R ≤ R-j.val := by unfold Window.anchor; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : i+1 ≤ R) : ((i+1:ℕ):ℝ) ≤ R)
    (by positivity : 0 ≤ 8*exp (-(t:ℝ)^19)*d))
  refine le_trans ?_ (s.allPrior_bound (by omega : i+1-m < R) (by omega : m < R)
    (by omega : R-j.val-(i+1) < R) (Nat.sub_le R ((powers t).right+1))
    (Nat.sub_le_sub_right hy (i+1)) hu g ((t:ℝ)^19))
  refine triple_support ?_
  intro x r y hx' hr' hy' px pr py
  unfold successful
  split
  next h => exact s.found_prior ht' hp (by omega) (by omega) hn (by omega) px pr py h.1 h.2 U g
  exact allPrior_nn _ _ _ _ _

end LinearCycles.Pieces
end
