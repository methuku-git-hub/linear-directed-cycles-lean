module

public import LinearCycles.SlidePrice

/-! Arbitrary local tests on the original letters, with missing positions contributing zero. The block of test locations may start at the observed cut. -/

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

theorem Selected.cut_count (s : Selected ht e p α ε H C u L b w R) (ha : a.fits R)
    (hl : 0 < l) (hl' : l < R) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hη : 0 ≤ η) (hf : (model ht e p w).keptAvg l F ≤ η)
    (S : Fin (a.left+1) → Finset ℕ)
    (hn : ∀ i, (S i).card ≤ n) (hd : ∀ i, ∀ k ∈ S i, 1 ≤ k ∧ k+l ≤ R) :
    (cutLaw ht e p R a w).mean (fun z => ∑ k ∈ S z.1, visit (p := p) F l z.2 k) ≤
      8*n*η + 2*l*((C:ℝ)+3)*log R := by
  let D := model ht e p w
  have hh : Fintype.card (Fin (a.left+1)) ≤ 2*R+1 := by
    rw [Fintype.card_fin]
    unfold Window.fits at ha
    omega
  have he : avg D.law l (insertTest D.test F) ≤ D.sigma l * η := by
    rw [mul_comm]
    exact (div_le_iff₀ (s.advance.1 _ hl').1).mp hf
  have hv := s.count_inner ha hh hl hF hη he (Law.point ()) S (fun z => z.1.1) hn hd
  rw [← first_avg _ (Law.point ())]
  exact hv

def watch (l : ℕ) (F : List (Letters X p) → ℝ) (z : Word X p R) (i : ℕ) :=
  if i+1+l ≤ R then visit (p := p) F l z (i+1) else 0

omit [Fintype V] in
theorem watch_unit (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (z : Word X p R) (i : ℕ) :
    0 ≤ watch l F z i ∧ watch l F z i ≤ 1 := by
  unfold watch
  split
  · exact hF _
  norm_num

def forwardBlock (t l R i : ℕ) :=
  ((Finset.range t).filter fun k => i+k+1+l ≤ R).image (fun k => i+k+1)

theorem forward_size (i : ℕ) : (forwardBlock t l R i).card ≤ t :=
  card_image_le.trans ((card_le_card (filter_subset _ _)).trans_eq (card_range _))

theorem forward_valid (i : ℕ) (hk : k ∈ forwardBlock t l R i) : 1 ≤ k ∧ k+l ≤ R := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  exact ⟨Nat.succ_pos _,(mem_filter.mp hj).2⟩

omit [Fintype V] in
theorem forward_sum (z : Word X p R) (i : ℕ) :
    ∑ k ∈ Finset.range t, watch l F z (i+k) =
      ∑ j ∈ forwardBlock t l R i, visit (p := p) F l z j := by
  rw [forwardBlock,sum_image (by intro x hx y hy h; dsimp at h; omega),sum_filter]
  rfl

end LinearCycles.Pieces
end
