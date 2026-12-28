module

public import LinearCycles.SuccessTriple

/-! Absorb all comparison, position and length costs in the gain from a successful predecessor. -/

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

theorem success_price (ht : 10^24 ≤ (t:ℝ)) (ht' : t ≤ R)
    (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (hc' : c ≤ t) (hd : 0 ≤ d) (hd' : d ≤ exp t) :
    8*(R:ℝ)^(C+1)*(c*((R:ℝ)*(8*exp (-(t:ℝ)^19)*d))) ≤ 1/(t:ℝ)^9 := by
  have hp : 0 < (t:ℝ) := by linarith
  have hr : (t:ℝ) ≤ R := by exact_mod_cast ht'
  have hu : 0 < R := by exact_mod_cast (hp.trans_le hr)
  have hv : 64+log (ratioLimit R C) + (t:ℝ) ≤ (t:ℝ)^19 := by
    have hh := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ t) (by decide : 2 ≤ 19)
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 8*(R:ℝ)^(C+1)*((R:ℝ)*((R:ℝ)*(8*exp (-(t:ℝ)^19)*exp t)))*(R:ℝ)^9 := by
      have : c ≤ R := hc'.trans hr
      gcongr
    _ = 64*ratioLimit R C*exp (-(t:ℝ)^19)*exp t := by unfold ratioLimit; ring
    _ ≤ exp 64*exp (log (ratioLimit R C))*exp (-(t:ℝ)^19)*exp t := by
      rw [exp_log (ratio_positive C hu)]
      have h₁ : 64 ≤ exp 64 := by linarith [add_one_le_exp (64:ℝ)]
      have h₂ := ratio_positive C hu
      gcongr
    _ ≤ 1 := by rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]; linarith

theorem Selected.success_bill (s : Selected ht e p α ε H C u L b w R)
    (ht' : 10^24 ≤ (t:ℝ)) (hp : 0 < J.val)
    (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (j : Fin ((powers t).right+1)) (hg : g • e = e)
    (hb : (model ht e p w).Before ε S) (hn : n < S)
    (hen : (model ht e p w).Envelope P G I v) (hv : ∀ m ∈ I, 0 ≤ v m)
    (hc : ∑ m ∈ I, v m ≤ (t:ℝ))
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (hd : d ≤ exp t) :
    bill ht e p w R (powers t) j g P G (fun i r y =>
      paidMean ht e (model ht e p w) n t h₀ (successful ht e p w J R t U) i r.length r y) ≤
        1/(t:ℝ)^9 := by
  have hd' : 0 ≤ d := (Nat.cast_nonneg _).trans (hu e)
  have hr : t ≤ R := by
    have hh : t ≤ (powers t).left := Nat.le_self_pow (by decide) t
    unfold Window.short at hs
    omega
  refine le_trans ?_ (success_price ht' hr hl hc hd' hd)
  exact s.spend_bill hs j hg hb hn hen hv (by positivity) successful_nn
    (fun _ hi _ _ hi' hm h => s.success_triple (by linarith) hp hs j hi hi' hm hu h)

end LinearCycles.Pieces
end
