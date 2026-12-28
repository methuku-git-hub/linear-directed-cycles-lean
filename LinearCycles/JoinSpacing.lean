module

public import LinearCycles.MarkWitness

/-! An explicit charge for every possible spacing violation at a join. -/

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
variable {J : p.sizes} {y z' r' : List (Letters X p)} {m₀ : ℕ}

def nearMarks (R : ℕ) (side : Bool) (x : List (Letters X p)) :=
  ∑ m ∈ p.sizes, markCount R side m x

def spacingLoss (R : ℕ) (x r y : List (Letters X p)) :=
  nearMarks R false x + nearMarks R true r + nearMarks R false r + nearMarks R true y

omit [Fintype V] in
theorem nearMarks_nn (R : ℕ) (side : Bool) (x : List (Letters X p)) :
    0 ≤ nearMarks R side x := sum_nonneg fun _ _ => count_nn _ _ _ _

omit [Fintype V] in
theorem nearMarks_le (side : Bool) (x : List (Letters X p)) (hq : m₀ ∈ p.sizes) :
    markCount R side m₀ x ≤ nearMarks R side x := single_le_sum (f := fun q => markCount R side q x) (fun _ _ => count_nn _ _ _ _) hq

omit [Fintype V] in
theorem spacingLoss_nn (R : ℕ) (x r y : List (Letters X p)) :
    0 ≤ spacingLoss R x r y :=
  add_nonneg (add_nonneg (add_nonneg (nearMarks_nn _ _ _) (nearMarks_nn _ _ _)) (nearMarks_nn _ _ _))
    (nearMarks_nn _ _ _)

omit [Fintype V] in
theorem spacing_join (hx : x.length < R) (hr : r'.length < R) (hy : y.length < R)
    (hz : Across J x r' y z') (hv : Violation p.sizes (mark (p := p)) z') :
    1 ≤ spacingLoss R x r' y := by
  unfold spacingLoss
  have h₁ := nearMarks_nn R false x
  have h₂ := nearMarks_nn R true r'
  have h₃ := nearMarks_nn R false r'
  have h₄ := nearMarks_nn R true y
  cases hz with
  | @first i j hi hj =>
    obtain ⟨q,hq,hl,a,ha,hm⟩ := old_tag (x := x.drop i) (r' := []) (y := r'.take (j+1))
      (J := J) (by simpa [joinedWord,setTag] using hv)
    simp only [List.length_nil,add_zero,List.length_take] at hl
    rw [List.append_nil,List.mem_append] at ha
    rcases ha with ha|ha
    · linarith [(mark_suffix hx (by omega) ha hm).trans (nearMarks_le _ _ hq)]
    linarith [(mark_prefix hr (by omega) ha hm).trans (nearMarks_le _ _ hq)]
  | @last i j hi hj =>
    obtain ⟨q,hq,hl,a,ha,hm⟩ := old_tag (x := r'.drop i) (r' := []) (y := y.take (j+1))
      (J := J) (by simpa [joinedWord,setTag] using hv)
    simp only [List.length_nil,add_zero,List.length_take] at hl
    rw [List.append_nil,List.mem_append] at ha
    rcases ha with ha|ha
    · linarith [(mark_suffix hr (by omega) ha hm).trans (nearMarks_le _ _ hq)]
    linarith [(mark_prefix hy (by omega) ha hm).trans (nearMarks_le _ _ hq)]
  | @both i j hi hj =>
    obtain ⟨q,hq,hl,a,ha,hm⟩ := old_tag hv
    rw [List.length_take] at hl
    rw [List.mem_append,List.mem_append] at ha
    rcases ha with (ha|ha)|ha
    · linarith [(mark_suffix hx (by omega) ha hm).trans (nearMarks_le _ _ hq)]
    · have hh : a ∈ r'.take r'.length := by simpa using ha
      linarith [(mark_prefix hr (by omega) hh hm).trans (nearMarks_le _ _ hq)]
    linarith [(mark_prefix hy (by omega) ha hm).trans (nearMarks_le _ _ hq)]

end LinearCycles.Pieces
end
