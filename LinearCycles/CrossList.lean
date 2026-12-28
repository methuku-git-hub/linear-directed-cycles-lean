module

public import LinearCycles.PricePair

/-! Twice applying the tax-weighted endpoint estimate pays for a guess between the ends of a crossing interval. -/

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

theorem Selected.pair_second (s : Selected ht e p α ε H C u L b w R)
    (hi : 0 < i) (hi' : i < R) (hk : k < R) (U : V → Finset V) (g : Aut X)
    (x r : List (Letters X p)) (n : ℕ) :
    let D := model ht e p w
    let F := weightedBack (D.guessRow n) (tailKernel ht e p w k) g U
    D.keptAvg i (fun y => D.keptAvg k (pricePair ht e p w n U g x r y)) ≤
      D.price x * (2 * F (g • endpoint ht e x)) := by
  let D := model ht e p w
  let K := tailKernel ht e p w k
  let f := fun v => D.guessRow n v * backList K U (g • v) (g • endpoint ht e x)
  have hf (v) : 0 ≤ f v := mul_nonneg (D.guess_nn n v) (back_nn (s.tail_st hk) U _ _)
  simp only [pair_last,endpoint_append,kept_scale]
  exact mul_le_mul_of_nonneg_left (s.price_test hi hi' (frame ht e (x++r)) f hf)
    (D.price_nn _)

theorem Selected.pair_total (s : Selected ht e p α ε H C u L b w R)
    (hl : 0 < l) (hl' : l < R) (hm : m < R) (hi : 0 < i) (hi' : i < R) (hk : k < R)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (g : Aut X) (n : ℕ) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m fun r => D.keptAvg i fun y =>
      D.keptAvg k (pricePair ht e p w n U g x r y)) ≤ 4*d := by
  let D := model ht e p w
  let K := tailKernel ht e p w k
  let F := weightedBack (D.guessRow n) K g U
  have hf (v) : 0 ≤ F v := sum_nonneg fun _ _ =>
    mul_nonneg (D.guess_nn n _) (back_nn (s.tail_st hk) U _ _)
  have hu' : ∑ v, F v ≤ d := weighted_cap e (s.tail_st hk) g hu n
  have he := s.price_test hl hl' g F hf
  refine le_trans (b := 2*(D.keptAvg l fun x => D.price x*F (g • endpoint ht e x))) ?_
    ((mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hu' (by norm_num)))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [← D.kept_scale]
  refine D.kept_mono fun x _ => D.kept_le (s.advance.1 _ hm).1 fun r _ => ?_
  exact (s.pair_second hi hi' hk U g x r n).trans_eq (mul_left_comm _ _ _)

end LinearCycles.Pieces
end
