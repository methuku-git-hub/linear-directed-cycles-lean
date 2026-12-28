module

public import LinearCycles.SeamScale

/-! The two remaining elementary-screen bounds needed to obtain the list tests. Both refer to the actual terminal laws and do not condition on observed lengths. -/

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

def EarlyEstimates (ht : VertexTransitive X) (e : V) (p : Plan) (α ε : ℝ)
    (H C u L b B : ℕ) (ξ : ℝ) :=
  ∀ (w : Edge X → ℝ) (R : ℕ), Selected ht e p α ε H C u L b w R →
    let t := cutRoot B R
    ∀ (J : p.sizes), seamFloor b t < J.val →
    EarlyBound ht e p w J R t (Law.point ()) (fun _ => []) (ξ/4) ∧
    ∀ m : ℕ, Selected ht e p α ε H C u L b w m → m ≤ shortWindow b C t →
      EarlyBound ht e p w J R t (endLaw ht e p m (cutWindow B m) w) readCut (ξ/4)

theorem Selected.middle_small (s : Selected ht e p α ε H C u L b w R)
    (s' : Selected ht e p α ε H C u L b w S) (hr : R ≤ S)
    (hB : 0 < B) (hb : 0 < b) (h : SeamScale H C b B R ξ)
    (sc : UniformScale α ε C B u)
    (hJ : seamFloor b (cutRoot B R) < J.val)
    (hj : (seamFloor b (cutRoot B R):ℝ)*(joinCost p J)^2 ≤ cutRoot B R)
    (hm : ShortMix (model ht e p w) b C (cutRoot B R) P G)
    (ha : EarlyBound ht e p w J R (cutRoot B R) P G (ξ/4)) :
    Middle ht e p w (tailLength B S) R (cutWindow B R) P G (target (spliceExponent b C B) R) ξ := by
  have hd := sc.dimensions R s.live.1
  have ht' : (10:ℝ)^24 ≤ cutRoot B R := by
    exact_mod_cast le_trans (by norm_num : 10^24 ≤ (10^24:ℕ)^10) hd.large
  have hh := s.middle_reduction ht' hd.short hd.log_small s'.advance.1
    (sc.dimensions S s'.live.1).tail (tail_mono hB hr) h.size h.logarithm hJ hj hm
    (exp_le_exp.mpr (nested_power hb hB rfl (le_trans (by norm_num : 2 ≤ 32) h.size))) ha
  intro j g u hg U hu
  exact (hh j g u hg U hu).trans (by linarith only [h.small])

end LinearCycles.Pieces
end
