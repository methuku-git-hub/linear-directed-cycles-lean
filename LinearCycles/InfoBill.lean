module

public import LinearCycles.InfoRate

/-! For the actual tilted future and the intervening mixture, information losses on crossing intervals have total cost at most the reciprocal terminal length. -/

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

theorem Selected.info_bill (s : Selected ht e p α ε H C u L b w R)
    (hs : (powers t).short R) (j : Fin ((powers t).right+1)) (hg : g • e = e)
    (hb : (model ht e p w).Before ε S) (hn : n < S)
    (hen : (model ht e p w).Envelope P G I v) (hv : ∀ m ∈ I, 0 ≤ v m)
    (hc : ∑ m ∈ I, v m ≤ (R:ℝ)) (hz : 32 ≤ z₀) (hd : z₀^2 ≤ J.val)
    (hl : log (ratioLimit R C) ≤ (z₀:ℝ)) (hm : ∀ m ∈ I, m ≤ z₀)
    (hu : ∀ b, ((U b).card:ℝ) ≤ exp z₀) :
    bill ht e p w R (powers t) j g P G (fun i r y =>
      paidMean ht e (model ht e p w) n t h₀ (infoSum ht e p w J U) i r.length r y) ≤
        1/(R:ℝ) := by
  refine le_trans ?_ (info_rate s.pos hc hz hd hl)
  refine s.spend_bill hs j hg hb hn hen hv (by unfold seamSaving; positivity) infoSum_nn ?_
  intro i hi m hmem hi' hm' h
  have hx : i+1 < R-j.val := (s.long_cut hs j hi).1
  have hm'' : m ≤ i := hm'.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) t).trans hi')
  have hd' : 1 ≤ exp z₀ := one_le_exp_iff.mpr (Nat.cast_nonneg _)
  refine (s.info_sum (by omega : i+1-m < R) (by omega : m < R) (by omega : R-j.val-(i+1) < R)
    hu hd' h J i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hh := hm m hmem
  unfold seamSaving
  gcongr

theorem splice_errors (ht : 10^24 ≤ (t:ℝ)) (hr : t ≤ R) (f : ℝ) :
    1/(t:ℝ)^85 + 2*((f + 2/(t:ℝ)^9) + (1/(R:ℝ) + 1/(t:ℝ)^9)) ≤ 2*f+9/(t:ℝ) := by
  have hh : 1 ≤ (t:ℝ) := by linarith
  have hp : 0 < (t:ℝ) := by linarith
  have hu : (t:ℝ) ≤ R := by exact_mod_cast hr
  have he := one_div_le_one_div_of_le hp hu
  have hv := one_div_le_one_div_of_le hp (le_self_pow₀ hh (by decide : (85:ℕ) ≠ 0))
  have hw := one_div_le_one_div_of_le hp (le_self_pow₀ hh (by decide : (9:ℕ) ≠ 0))
  simp only [div_eq_mul_inv,one_mul] at he hv hw ⊢
  linarith

end LinearCycles.Pieces
end
