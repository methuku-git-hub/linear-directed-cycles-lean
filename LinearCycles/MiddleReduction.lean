module

public import LinearCycles.InfoBill
public import LinearCycles.ShortMix

/-! The complete middle-vertex estimate apart from the early screens. There is one remaining probability to bound, independent of all lists and of the initial frame. -/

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
variable {z₀ : ℕ}

def EarlyBound (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (R t : ℕ) (P : Law T) (G : T → List (Letters X p)) (f : ℝ) :=
  ∀ (j : Fin ((powers t).right+1)) (g : Aut X), g • e = e →
    bill ht e p w R (powers t) j g P G (freeMean (model ht e p w) (earlyLoss ht e p w J)) ≤ f

theorem Selected.middle_reduction (s : Selected ht e p α ε H C u L b w R)
    (ht' : 10^24 ≤ (t:ℝ)) (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (hb : (model ht e p w).Before ε S) (hn : n < S) (hi : (powers t).left+1 ≤ n)
    (hz : 32 ≤ shortWindow b C t) (hl' : log (ratioLimit R C) ≤ (shortWindow b C t:ℝ))
    (hJ : seamFloor b t < J.val) (hj : (seamFloor b t:ℝ)*(joinCost p J)^2 ≤ t)
    (hm : ShortMix (model ht e p w) b C t P G)
    (hd : d ≤ exp (shortWindow b C t)) (ha : EarlyBound ht e p w J R t P G f) :
    Middle ht e p w n R (powers t) P G d (2*f+9/(t:ℝ)) := by
  intro j g h hg U hu
  have hp : 0 < J.val := by omega
  have hb' : 0 < b := by
    have hh := s.plan.bounds.exp
    rw [s.plan.power] at hh
    omega
  obtain ⟨hr,I,v,hen,hv,hlm,hc⟩ := hm
  have h₁ := (nested_le (t := t) C hb').2
  have h₂ := (nested_le (t := t) C hb').1.trans h₁
  have h₃ : t ≤ R := by
    have hh : t ≤ (powers t).left := Nat.le_self_pow (by decide) t
    unfold Window.short at hs
    omega
  have hd' : (shortWindow b C t)^2 ≤ J.val :=
    (Nat.pow_le_pow_right (by omega : 1 ≤ shortWindow b C t) (by omega : 2 ≤ C+3)).trans
      ((root_le (by omega : 0 < C+3)).trans hJ.le)
  have hc' := hc.trans (Nat.cast_le.mpr h₁)
  have hu' := fun z => (hu z).trans hd
  have hh := s.info_bill (h₀ := h) hs j hg hb hn hen hv (hc'.trans (Nat.cast_le.mpr h₃))
    hz hd' hl' hlm hu'
  exact (s.passing_joins ht' hp hs hl j hg hb hn hi hen hv hc'
    ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans hj) (fun r => (hr r).trans h₂)
    hu (hd.trans (exp_le_exp.mpr (Nat.cast_le.mpr h₂))) (s.broken_cover J U t)
    earlyLoss_nn infoSum_nn (ha j g hg) hh).trans (splice_errors ht' h₃ f)

end LinearCycles.Pieces
end
