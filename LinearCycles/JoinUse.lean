module

public import LinearCycles.JoinScale
public import LinearCycles.UniformScale

/-! The failure bound for each of the two kinds of intervening walk, uniformly in the terminal cut and both rotations. -/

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
variable {g g' : Aut X} {S : ℕ} {J : p.sizes}
variable (s : Selected ht e p α ε H C u L b w R)
  (hD : Dimensions α ε C B R) (ht' : t = cutRoot B R)
  (hp : 0 < J.val) (hc : (seamFloor b t:ℝ)*(joinCost p J)^2 ≤ t)
  (hk : (powers t).anchor R ≤ k) (hk' : k ≤ R) (hg : g • e = e)
include s hD ht' hp hc hk hk' hg

theorem Selected.empty_failure (hd : 1 ≤ seamFloor b t) :
    (cutLaw ht e p R (powers t) w).mean (fun z =>
      joinFailure ht e p w J R t k g z.1.val z.2 0 []) ≤ 2/(t:ℝ)^9 := by
  subst t
  have hbig : (10:ℝ)^24 ≤ cutRoot B R := by
    exact_mod_cast le_trans (by norm_num : 10^24 ≤ (10^24:ℕ)^10) hD.large
  have hh := s.splice_mixture J hp hbig hD.short hD.log_small hk hk' hg
    ((model ht e p w).empty_envelope (Law.point ())) (fun _ _ => zero_le_one)
    (le_trans (mul_le_mul_of_nonneg_right (by rw [sum_singleton]; exact_mod_cast hd)
      (sq_nonneg _)) hc)
  simpa only [Law.mean_const,List.length_nil] using hh

theorem Selected.short_failure (ss : Selected ht e p α ε H C u L b w S)
    (hs : a.short S) (j : Fin (a.right+1)) (hg' : g' • e = e)
    (hz : 8 ≤ shortWindow b C t) (hm : S ≤ shortWindow b C t) :
    let G := fun r => turn (rotate g') (cutWord (R := S) (X := X) (p := p) j r)
    (cutLaw ht e p R (powers t) w).mean (fun z =>
      (cutLaw ht e p S a w).mean (fun r =>
        joinFailure ht e p w J R t k g z.1.val z.2 (G r).length (G r))) ≤ 2/(t:ℝ)^9 := by
  subst t
  have hbig : (10:ℝ)^24 ≤ cutRoot B R := by
    exact_mod_cast le_trans (by norm_num : 10^24 ≤ (10^24:ℕ)^10) hD.large
  exact s.splice_mixture J hp hbig hD.short hD.log_small hk hk' hg
    ((ss.cut_envelope hs j).turn (preserved ht e p w g' hg')) (fun _ _ => by positivity)
    ((mul_le_mul_of_nonneg_right (short_price hz hm) (sq_nonneg _)).trans hc)

end LinearCycles.Pieces
end
