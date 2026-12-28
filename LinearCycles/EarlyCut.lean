module

public import LinearCycles.FillTail
public import LinearCycles.JoinUse

/-! The first few cut positions have negligible total mass. The tilt is at most one and the normalizer has a uniform power lower bound. -/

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
open Tests
variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}

theorem early_sum (P : Law T) (Y : T → ℕ → ℝ) (hd : 0 < d) (N t : ℕ) :
    Z P Y N d * (joint P Y N d).mean (fun z => earlyCut t z.1.val) ≤ (t:ℝ)^2 := by
  rw [joint_mean P Y N d (fun i _ => earlyCut t i)]
  let S := (Finset.range (N+1)).filter (fun i => i < t^2)
  refine le_trans (b := ∑ i ∈ Finset.range (N+1), if i < t^2 then (1:ℝ) else 0)
    (sum_le_sum fun i _ => ?_) ?_
  · by_cases hi : i < t^2
    · simpa only [earlyCut,ite_eq_left hi,mul_one,wbar] using wbar_le P Y hd N i
    simp only [earlyCut,ite_eq_right hi,mul_zero,Law.mean_const,le_refl]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hh : S ⊆ Finset.range (t^2) := fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  exact_mod_cast (card_le_card hh).trans_eq (card_range _)

theorem Selected.early_mean (s : Selected ht e p α ε H C u L b w R)
    (ht' : 10^24 ≤ (t:ℝ)) (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24) :
    (cutLaw ht e p R (powers t) w).mean (fun z => earlyCut t z.1.val) ≤ 1/(t:ℝ)^85 := by
  let a := powers t
  let Z' := normalizer ht e p R a w
  let P := cutLaw ht e p R a w
  have hn : 0 ≤ P.mean (fun z => earlyCut t z.1.val) := P.ge_zero fun _ => by
    unfold earlyCut
    split <;> norm_num
  have he : Z' * P.mean (fun z => earlyCut t z.1.val) ≤ (t:ℝ)^2 :=
    early_sum _ _ a.pos _ _
  have hx : 0 < (t:ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ)^87)
  exact (mul_le_mul_of_nonneg_right (s.cut_mass ht' hs hl) hn).trans (he.trans_eq (by field_simp))

end LinearCycles.Pieces
end
