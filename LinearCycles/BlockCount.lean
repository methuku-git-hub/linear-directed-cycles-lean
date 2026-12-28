module

public import LinearCycles.CutTests

/-! Explicit block count for adaptive sets of sites. Missing sites can be
omitted. The optional first position costs one additional occurrence. -/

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
variable {t : ℝ} {G : List (Letters X p) → ℝ} {S : Finset ℕ}
variable {B : Type} [Fintype B] [Nonempty B]

variable (s : Selected ht e p α ε H C u L b w R) (ha : a.fits R)
    (hB : Fintype.card B ≤ 2*R+1)
include s ha hB

theorem Selected.choice_price :
    log ((Fintype.card B:ℝ) * (((a.left+1:ℕ):ℝ)*(8*(R:ℝ)^C))) ≤
      ((C:ℝ)+3)*log R := by
  have hr := s.scale.2
  have hl : a.left+1 ≤ R := by unfold Window.fits at ha; omega
  have hp : (24:ℝ) ≤ R := by exact_mod_cast (show 24 ≤ R by omega)
  have hx : 0 < (R:ℝ) := by linarith
  have hm : (Fintype.card B:ℝ) ≤ 3*R := by
    exact_mod_cast (show Fintype.card B ≤ 3*R by omega)
  have he : ((a.left+1:ℕ):ℝ) ≤ R := by exact_mod_cast hl
  have hh : (Fintype.card B:ℝ) * (((a.left+1:ℕ):ℝ)*(8*(R:ℝ)^C)) ≤ (R:ℝ)^(C+3) := by
    refine (mul_le_mul hm (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 8*(R:ℝ)^C))
      (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (R:ℝ)^C*(R:ℝ)^2)]
  refine (log_le_log (by positivity) hh).trans_eq ?_
  rw [log_pow]; push_cast; rfl

variable (hl : 0 < l) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (ht' : 0 ≤ t)
    (hg : let D := model ht e p w
          avg D.law l (insertTest D.test G) ≤ D.sigma l*t)
include hl hG ht' hg

theorem Selected.count_inner (P : Law T) (sets : B → Finset ℕ) (k : CutSample X p R a T → B)
    (hn : ∀ y, (sets y).card ≤ n) (hd : ∀ y, ∀ i ∈ sets y, 1 ≤ i ∧ i+l ≤ R) :
    (sample ht e p R a w P).mean (fun z => ∑ i ∈ sets (k z), visit (p := p) G l z.1.2 i) ≤
      8*n*t + 2*l*((C:ℝ)+3)*log R := by
  have hr := s.pos
  let K := ((a.left+1:ℕ):ℝ)*(8*(R:ℝ)^C)
  have hh := adaptive_count (P := sample ht e p R a w P)
    (f := fun z i => visit (p := p) G l z.1.2 i) sets k hl
    (by unfold K; positivity : 0 < K) (by positivity : 0 ≤ 4*t) (fun _ _ => hG _) hn
    (fun y S hs hu => s.cut_visits hG ht' hg hu (fun i hi => hd y i (hs hi)) a P)
  have hc := mul_le_mul_of_nonneg_left (s.choice_price ha hB) (Nat.cast_nonneg (α := ℝ) l)
  exact hh.trans (by unfold K; linarith)

theorem Selected.block_count (P : Law T) (sets : B → Finset ℕ) (k : CutSample X p R a T → B)
    (hn : ∀ y, (sets y).card ≤ n) (hd : ∀ y, ∀ i ∈ sets y, i+l ≤ R) :
    (sample ht e p R a w P).mean (fun z => ∑ i ∈ sets (k z), visit (p := p) G l z.1.2 i) ≤
      1 + (8*n*t + 2*l*((C:ℝ)+3)*log R) := by
  have hh := s.count_inner ha hB hl hG ht' hg P (fun y => (sets y).erase 0) k
    (fun y => (card_le_card (erase_subset _ _)).trans (hn y)) (fun y i hi =>
      ⟨Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hi).1,hd y i (mem_of_mem_erase hi)⟩)
  let Q := sample ht e p R a w P
  refine le_trans ?_ (add_le_add_right hh 1)
  rw [← Q.mean_const 1,← Q.plus]
  apply Q.mono
  intro z
  by_cases he : 0 ∈ sets (k z)
  · rw [← add_sum_erase _ _ he]
    exact add_le_add_left (hG _).2 _
  rw [erase_eq_of_notMem he]
  linarith

end LinearCycles.Pieces
end
