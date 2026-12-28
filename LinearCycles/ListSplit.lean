module

public import LinearCycles.ChosenWalk

/-! Apply the list test with the first retained length above the splice threshold. At most one shorter constituent precedes it. -/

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
variable {δ η : ℝ} {S : ℕ} {A : Kernel V}

theorem smaller_guess (h : Guess A K (target η S) ξ)
    (hS : (R:ℝ)^δ ≤ S) (hη : 0 ≤ η) (hg : γ ≤ δ*η) (hr : 1 ≤ R) :
    Guess A K (target γ R) ξ := by
  have hv : (R:ℝ)^γ ≤ (S:ℝ)^η := by
    refine (rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hg).trans ?_
    rw [rpow_mul (by positivity)]
    exact rpow_le_rpow (by positivity) hS hη
  exact fun a L hl => h a L fun y => (hl y).trans (exp_le_exp.mpr hv)

def SpliceLists (ht : VertexTransitive X) (e : V) (p : Plan) (α ε : ℝ)
    (H C u L b B : ℕ) (δ η ξ : ℝ) :=
  ∀ (w : Edge X → ℝ) (R S : ℕ), Selected ht e p α ε H C u L b w R →
    Selected ht e p α ε H C u L b w S → S ≤ R →
    let E := tailKernel ht e p w (tailLength B R)
    let F := family ht e p (cutWindow B) w
    Guess E (F S) (target η S) ξ ∧
    ∀ m : ℕ, Selected ht e p α ε H C u L b w m → (m:ℝ) ≤ (S:ℝ)^δ →
      Guess E (conv (F m) (F S)) (target η S) ξ

theorem Trial.with_lists (h : Trial ht e p α ε H C u L b) (g : UniformScale α ε C B u)
    (hl : SpliceLists ht e p α ε H C u L b B δ η ξ) (hd : δ ≤ 1) (he : 0 ≤ η)
    (hg : γ ≤ δ*η) (hg' : γ ≤ 1/2) :
    ∃ R K, u^40 ≤ 4*R ∧ R ≤ Pieces.limit V ∧ WalkScale X e R K γ ξ := by
  refine h.kernel (fun R hr => (g.dimensions R hr).short)
    (fun R hr => (g.dimensions R hr).tail) g.atom hg'
    (fun _ R s => s.smooth (g.dimensions R s.live.1).smooth) ?_
  intro q R S sr ss hs
  by_cases hS : (R:ℝ)^δ ≤ S
  · exact Or.inl (smaller_guess (hl q R S sr ss hs).1 hS he hg sr.pos)
  have hx : (R:ℝ)^δ ≤ R := (rpow_le_rpow_of_exponent_le (by exact_mod_cast sr.pos) hd).trans_eq
    (rpow_one _)
  exact Or.inr (smaller_guess ((hl q R R sr sr le_rfl).2 S ss (le_of_not_ge hS)) hx he hg sr.pos)

end LinearCycles.Pieces
end
