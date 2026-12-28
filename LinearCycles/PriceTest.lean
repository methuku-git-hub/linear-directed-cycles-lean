module

public import LinearCycles.TaxedTest
public import LinearCycles.InfoPrice

/-! For each positive retained length, multiplying by the price makes the endpoint measure bounded by twice counting measure, in any frame. -/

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

theorem Selected.price_test (s : Selected ht e p α ε H C u L b w R)
    (hk : 0 < k) (hk' : k < R) (g : Aut X) (F : V → ℝ) (hf : ∀ v, 0 ≤ F v) :
    let D := model ht e p w
    D.keptAvg k (fun x => D.price x * F (g • endpoint ht e x)) ≤ 2 * ∑ v, F v := by
  let D := model ht e p w
  have hh := mul_le_mul_of_nonneg_left (s.taxed_test hk hk' g F hf) (exp_pos (p.score k)).le
  rw [← D.kept_scale,← mul_assoc,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one] at hh
  refine le_trans (D.kept_mono ?_) hh
  intro x hx
  rw [Model.price,hx,exp_sub,div_eq_mul_inv,← exp_neg,mul_assoc]
  exact le_rfl

theorem Selected.post_price (s : Selected ht e p α ε H C u L b w R)
    (hk : 0 < k) (hk' : k < R) (g : Aut X) (n : ℕ) :
    let D := model ht e p w
    D.keptAvg k (fun x => D.price x * D.guessRow n (g • endpoint ht e x)) ≤ 2 :=
  (s.price_test hk hk' g _ (guess_nn _ n)).trans
    ((mul_le_mul_of_nonneg_left (guess_sum _ n) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _))

theorem Selected.pre_price (s : Selected ht e p α ε H C u L b w R)
    (hk : 0 < k) (hk' : k < R) (hm : m < R) (n : ℕ) :
    let D := model ht e p w
    D.keptAvg k (fun x => D.keptAvg m fun r =>
      D.price x * D.guessRow n (endpoint ht e (x++r))) ≤ 2 := by
  let D := model ht e p w
  let K := tailKernel ht e p w m
  let F := fun v => ∑ b, K v b * D.guessRow n b
  have hs := s.tail_st hm
  have hf (v) : 0 ≤ F v := sum_nonneg fun _ _ => mul_nonneg (hs.nonneg _ _) (D.guess_nn n _)
  have hu : ∑ v, F v ≤ 1 := by
    unfold F K
    rw [sum_comm]
    simp_rw [← Finset.sum_mul,hs.col,one_mul]
    exact D.guess_sum _
  refine le_trans (D.kept_mono ?_) ((s.price_test hk hk' 1 F hf).trans
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)))
  intro x _
  rw [one_smul,D.kept_scale]
  simp only [endpoint_append]
  exact le_of_eq (congrArg (D.price x * ·) (kept_endpoint ht e p w (frame ht e x) m (D.guessRow n)))

end LinearCycles.Pieces
end
