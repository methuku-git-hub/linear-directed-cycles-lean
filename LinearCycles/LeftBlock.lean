module

public import LinearCycles.EndProbe

/-! The initial endpoint of the tilted cut obeys the adaptive block estimate for every bounded nonnegative local test. -/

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
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}

omit [Fintype V] in
theorem left_watch (hl₀ : 0 < l) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (z : CutWord X p R a)
    (j : Fin (a.right+1)) :
    probe true l F (cutWord j z) ≤ watch l F z.2 z.1.val := by
  have he : R-j.val ≤ (List.ofFn z.2).length := by simp
  have hh : (cutWord j z).length = R-j.val-(z.1.val+1) := part_length _ _ he
  by_cases hl : l ≤ (cutWord j z).length
  · have hm : z.1.val+1 ≤ R-j.val := by omega
    have hu := part_part (List.ofFn z.2) hm (hl.trans_eq hh) 0
    simp only [Nat.add_zero] at hu
    rw [probe,ite_eq_left hl,watch,ite_eq_left (by omega),visit,← hu]
    simp [portion,part,cutWord]
  rw [probe,ite_eq_right hl]
  exact (watch_unit hF _ _).1

theorem Selected.left_block (s : Selected ht e p α ε H C u L b w R)
    (ht' : 10^24 ≤ (t:ℝ)) (hs : (powers t).short R) (hlog : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (hl : 0 < l) (hl' : l < R) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hη : 0 ≤ η) (hf : (model ht e p w).keptAvg l F ≤ η)
    (j : Fin ((powers t).right+1)) :
    t * (cutLaw ht e p R (powers t) w).mean (fun z => probe true l F (cutWord j z)) ≤
      8*t*η + 2*l*((C:ℝ)+3)*log R + 1 := by
  have h := s.slide ht' hs hlog (watch l F) (watch_unit hF)
  dsimp only at h
  simp_rw [forward_sum] at h
  refine (mul_le_mul_of_nonneg_left (Law.mono _ (fun z => left_watch hl hF z j))
    (Nat.cast_nonneg t)).trans (h.trans (add_le_add_left ?_ _))
  exact s.cut_count (Window.fits_short hs) hl hl' hF hη hf
    (fun i => forwardBlock t l R i.val) (fun _ => forward_size _) (fun _ _ => forward_valid _)

end LinearCycles.Pieces
end
