module

public import LinearCycles.SeamParts
public import LinearCycles.JoinSupport

/-! If the tagged splice has a predecessor, the original list event is counted at the corresponding split point. The statement uses only the raw and retained support of the three constituent words. -/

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

theorem transfer_hit (he : x.length+r'.length = i+1) (hj : j+1 < x.length)
    (hn : i+1 ≤ N)
    (hh : let D := model ht e p w
          let z := joinedWord J x r' ++ y
          D.saved (N-(i+1)) (D.last (part z (i+1) N)) ≤
            exp (p.score (i-j-r'.length) - c - D.tax (part z (j+1) (i+1-r'.length))) *
              D.saved (N-(j+1)) (D.last (part z (j+1) N)))
    (U : V → Finset V) (g : Aut X) :
    onePrior ht e p w U N c g i j x r' y = hitList ht e g U x (r'++y) := by
  dsimp only at hh
  have hf : part (joinedWord J x r' ++ y) (i+1) N = y.take (N-(i+1)) := by
    rw [← he,future_part J x r' y (he.trans_le hn)]
  rw [hf,show i+1-r'.length = x.length by omega,free_part,join_tax,
    earlier_part J x r' y (he.trans_le hn) hj.le,he] at hh
  change (model ht e p w).saved _ (endpoint ht e _) ≤ _ *
    (model ht e p w).saved _ (endpoint ht e (joinedWord J (x.drop (j+1)) r' ++ y.take (N-(i+1)))) at hh
  rw [endpoint_append ht e (joinedWord _ _ _),join_frame,← endpoint_append,
    show i-j-r'.length = (x.drop (j+1)).length by rw [List.length_drop]; omega] at hh
  rw [onePrior,ite_eq_left hj,split_hit hh]

def successAt (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (R t i : ℕ) (x r y : List (Letters X p)) :=
  prior (tiltedWord ht e p R (powers t) w (joinedWord J x r ++ y))
    (t^25) (t^50) ((t:ℝ)^6) i

theorem Selected.found_prior (s : Selected ht e p α ε H C u L b w R)
    (ht' : 100 ≤ (t:ℝ)) (hp : 0 < J.val) (he : x.length+r'.length = i+1)
    (hr : r'.length ≤ t) (hn : t^100 ≤ (powers t).anchor R-(i+1))
    (hy : (powers t).anchor R ≤ i+1+y.length)
    (hx' : (model ht e p w).Possible x) (hr' : (model ht e p w).Possible r')
    (hy' : (model ht e p w).Possible y)
    (hw : intact ht e p w J x r' y) (hh : successAt ht e p w J R t i x r' y)
    (U : V → Finset V) (g : Aut X) :
    hitList ht e g U x (r'++y) ≤ allPrior ht e p w U ((powers t).anchor R) ((t:ℝ)^19) g i x r' y := by
  obtain ⟨j,h₁,h₂,h₃⟩ := hh
  have h₀ : 100 ≤ t := by exact_mod_cast ht'
  have hv : t < t^25 := lt_of_lt_of_le (by nlinarith : t < t^2)
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 25))
  have hN : i+1 ≤ (powers t).anchor R := by
    have : 0 < t^100 := by positivity
    omega
  have hl : (powers t).anchor R ≤ (joinedWord J x r' ++ y).length := by
    rwa [List.length_append,joined_length,he]
  have hq := join_saved hp hx' hr' hy' s.advance.1 hw hN hl (Nat.sub_le _ _)
  have hk := previous_kernel ht' s.plan.wide.upper s.plan.score_eq
    (by omega : j ≤ i) (by nlinarith : r'.length ≤ t^2)
    (by omega) (by omega) (by omega) hn hN hl h₃ hq
  dsimp only at hk
  rw [← s.plan.score_eq] at hk
  rw [← transfer_hit he (by omega : j+1 < x.length) hN hk U g]
  exact single_le_sum (f := fun j => onePrior ht e p w U ((powers t).anchor R) ((t:ℝ)^19) g i j x r' y)
    (fun _ _ => onePrior_nn _ _ _ _ _ _) (mem_range.mpr (by omega))

end LinearCycles.Pieces
end
