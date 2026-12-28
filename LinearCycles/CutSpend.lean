module

public import LinearCycles.FillMean

/-! Drop the tilt for estimates with enough room for a polynomial loss. Each possible initial position is charged the unnormalized cost of its terminal segment. -/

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
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}

theorem Selected.cut_spend (s : Selected ht e p α ε H C u L b w R)
    (hs : a.short R) (j : Fin (a.right+1)) (hg : g • e = e) (hc : 0 ≤ c)
    (F : ℕ → List (Letters X p) → ℝ) (hn : ∀ i y, 0 ≤ F i y)
    (hf : ∀ i ≤ a.left, (model ht e p w).keptAvg (R-j.val-(i+1)) (F i) ≤ c) :
    (cutLaw ht e p R a w).mean (fun z => F z.1.val (rotated g j z)) ≤ 8*(R:ℝ)^(C+1)*c := by
  let D := model ht e p w
  let W := D.terminalLaw R
  let Y := scores (level ht e p R a w) a.incline
  rw [Law.mean,Fintype.sum_prod_type]
  refine le_trans (b := ∑ _ : Fin (a.left+1), 8*(R:ℝ)^C*c) (sum_le_sum fun r _ => ?_) ?_
  · have hr := Nat.le_of_lt_succ r.isLt
    have hl := (s.long_cut hs j hr).1
    have hh := s.part_mean (Nat.succ_pos r.val) hl (Nat.sub_le _ _)
      (fun x => F r.val (turn (rotate g) x)) (fun x => hn _ _)
    dsimp only at hh
    rw [kept_turn _ (preserved ht e p w g hg) _ (F r.val)] at hh
    refine le_trans (le_trans ?_ hh) (mul_le_mul_of_nonneg_left (hf _ hr) (by positivity))
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (joint_le W Y a.pos (r,z)) (hn _ _)
  have hl : ((a.left+1:ℕ):ℝ) ≤ R := by
    unfold Window.short at hs
    exact_mod_cast (by omega : a.left+1 ≤ R)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 8*(R:ℝ)^C*c)).trans_eq (by ring)

variable {I : Finset ℕ} {v : ℕ → ℝ}

theorem spend_length (hen : D.Envelope P G I v) (hv : ∀ m ∈ I, 0 ≤ v m)
    (k : ℕ) (F : ℕ → List (Letters X p) → List (Letters X p) → ℝ)
    (hn : ∀ m r y, 0 ≤ F m r y)
    (hf : ∀ m ∈ I, D.keptAvg m (fun r => D.keptAvg k (F m r)) ≤ c) :
    D.keptAvg k (fun y => P.mean fun r => F (G r).length (G r) y) ≤ (∑ m ∈ I, v m)*c := by
  rw [← mean_kept D P k (fun r => F (G r).length (G r)),Finset.sum_mul]
  exact le_trans (hen.read (fun m r => D.keptAvg k (F m r))
      (fun m r => D.kept_nn _ (hn m r)))
    (sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hf m hm) (hv m hm))

end LinearCycles.Pieces
end
