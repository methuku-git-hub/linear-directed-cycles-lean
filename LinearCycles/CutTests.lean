module

public import LinearCycles.CutRegularity
public import LinearCycles.TrimmedAtom
public import LinearCycles.AdaptiveCount

/-! Tests on disjoint subwords of a terminal trajectory, including the
change of measure that chooses a cut and any independent auxiliary randomness. -/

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

abbrev CutSample (X : Digraph V) (p : Plan) (R : ℕ) (a : Window) (T : Type) :=
  (Fin (a.left+1) × Word X p R) × T

def sample (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (q : Edge X → ℝ) (P : Law T) : Law (CutSample X p R a T) :=
  tensor (joint ((model ht e p q).terminalLaw R) (scores (level ht e p R a q) a.incline)
    a.left a.depth) P

theorem sample_bound (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (q : Edge X → ℝ) (P : Law T) (f : Word X p R → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (sample ht e p R a q P).mean (fun x => f x.1.2) ≤
      ((a.left+1:ℕ):ℝ)*((model ht e p q).terminalLaw R).mean f := by
  let W := (model ht e p q).terminalLaw R
  let Y := scores (level ht e p R a q) a.incline
  rw [sample,first_avg (joint W Y a.left a.depth) P (fun z => f z.2),
    Law.mean,Fintype.sum_prod_type]
  refine le_trans (b := ∑ _ : Fin (a.left+1), W.mean f)
    (sum_le_sum fun i _ => ?_) (by simp [W])
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (joint_le W Y a.pos (i,z)) (hf z)

def visit (G : List (Letters X p) → ℝ) (l : ℕ) (z : Word X p R) (i : ℕ) :=
  G (part (List.ofFn z) i (i+l))

variable (s : Selected ht e p α ε H C u L b w R)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (ht' : 0 ≤ t)
    (hg : let D := model ht e p w
          avg D.law l (insertTest D.test G) ≤ D.sigma l*t)
    (hs : Spaced S l) (hr : ∀ i ∈ S, 1 ≤ i ∧ i+l ≤ R)
include s hG ht' hg hs hr

theorem Selected.joint_visit :
    ((model ht e p w).terminalLaw R).mean (fun z => ∏ i ∈ S, visit (p := p) G l z i) ≤
      8*(R:ℝ)^C*(4*t)^S.card := by
  let D := model ht e p w
  have hu := s.scale.2
  have hh := joint_bound D.law D.test_unit s.plan.bounds.small
    (n := R-1) (fun i hi => (s.advance.1 i (by omega)).2)
    ht' (fun x => (hG x).1) hg hs (d := 1) (fun i hi => by
      obtain ⟨h₁,h₂⟩ := hr i hi
      exact ⟨h₁,by omega⟩)
  have he := s.block_cost (i := 1) (j := R) (by decide) (by omega) le_rfl
    (by positivity : 0 ≤ (4*t)^S.card) (inspect_nonneg (fun x => (hG x).1) l 1 S) hh
  refine le_trans (le_of_eq ?_) he
  apply Law.congr
  intro z _
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨h₁,h₂⟩ := hr i hi
  unfold visit
  rw [part_part _ (by omega) (by omega),show 1+(i-1)=i by omega,
    show 1+(i-1+l)=i+l by omega]

theorem Selected.cut_visits (a : Window) (P : Law T) :
    (sample ht e p R a w P).mean (fun z => ∏ i ∈ S, visit (p := p) G l z.1.2 i) ≤
      (((a.left+1:ℕ):ℝ)*(8*(R:ℝ)^C))*(4*t)^S.card := by
  rw [mul_assoc ((a.left+1:ℕ):ℝ)]
  exact (sample_bound ht e p R a w P _ (fun _ => prod_nonneg fun _ _ => (hG _).1)).trans
    (mul_le_mul_of_nonneg_left (s.joint_visit hG ht' hg hs hr) (by positivity))

end LinearCycles.Pieces
end
