module

public import LinearCycles.LocalEnds

/-! A fresh retained interval has the local bounds at either end uniformly in its length. -/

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
variable {Y : List (Letters X p) → ℕ → ℝ} {N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}
variable {P : Law T} {G : T → List (Letters X p)} {D : Model (Letters X p) V}
variable {side : Bool}

def freshLaw (D : Model (Letters X p) V) (hp : 0 < D.sigma n) : Law (Fin n → Letters X p) where
  mass x := (raw D.law n).mass x * weight D.test (List.ofFn x) / D.sigma n
  nonneg x := div_nonneg (mul_nonneg ((raw _ _).nonneg _) (weight_mem D.test_unit _).1) hp.le
  norm := by rw [← sum_div]; exact div_self hp.ne'

theorem fresh_mean (D : Model (Letters X p) V) (hp : 0 < D.sigma n)
    (F : List (Letters X p) → ℝ) :
    (freshLaw D hp).mean (fun x => F (List.ofFn x)) = D.keptAvg n F := by
  simp only [Law.mean,freshLaw,div_mul_eq_mul_div,← sum_div,mul_assoc,keptAvg,avg]

theorem probeCost_ge (C B l : ℕ) (hd : 0 ≤ d) : d ≤ probeCost C B l d := by
  have hh := factor_big C B
  have hp : 0 ≤ localFactor C B := by linarith
  have hx : 1 ≤ localFactor C B * ((l:ℝ)+1) := one_le_mul_of_one_le_of_one_le
    (by linarith) (by simp)
  exact le_mul_of_one_le_left hd hx

theorem Selected.local_fresh (s : Selected ht e p α ε H C u L b w R) (hn : n < R)
    (B : ℕ) (side : Bool) :
    LocalEnd (model ht e p w) C B side
      (freshLaw (model ht e p w) (s.advance.1 n hn).1) List.ofFn := by
  intro l _ F hF d hd h₁ _
  rw [fresh_mean]
  exact (s.kept_probe hF hd h₁ hn side).trans (mul_le_mul_of_nonneg_left
    (probeCost_ge C B l hd) (by norm_num))

end LinearCycles.Pieces
end
