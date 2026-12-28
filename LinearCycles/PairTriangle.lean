module

public import LinearCycles.SpreadGap

/-! Reindex ordered positions by their inclusive gap and sum the resulting costs. The index zero is omitted throughout since it is always cut off. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}
open Tests
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}

theorem sum_by_gap (R : ℕ) (F G : ℕ → ℕ → ℝ)
    (he : ∀ i j, 1 ≤ i → i ≤ j → j < R → F i j = G (j+1-i) i) :
    ∑ i ∈ Ico 1 R, ∑ j ∈ Ico i R, F i j =
      ∑ l ∈ Ico 1 R, ∑ i ∈ Icc 1 (R-l), G l i := by
  rw [sum_sigma' _ (fun i => Ico i R) F,sum_sigma' _ (fun l => Icc 1 (R-l)) G]
  refine sum_nbij' (fun z => ⟨z.2+1-z.1,z.1⟩) (fun z => ⟨z.2,z.2+z.1-1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Ico,mem_Icc] at *
    omega
  · rintro ⟨l,i⟩ h
    simp only [mem_sigma,mem_Ico,mem_Icc] at *
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Ico] at h
    rw [show i+(j+1-i)-1 = j by omega]
  · rintro ⟨l,i⟩ h
    simp only [mem_sigma,mem_Ico,mem_Icc] at h
    rw [show i+l-1+1-i = l by omega]
  rintro ⟨i,j⟩ h
  simp only [mem_sigma,mem_Ico] at h
  exact he i j h.1.1 h.2.1 h.2.2

def posPair (ht : VertexTransitive X) (e : V) (p : Plan) (a : Pair p.radius) (v z : V)
    (o : CutWord X p R c) (i j : ℕ) :=
  let x := List.ofFn o.2
  orbitPair X (slotVisit ht e p i a.1.val x) (slotVisit ht e p j a.2.val x) v z

def triangle (R : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Ico 1 R, ∑ j ∈ Ico i R, F i j

theorem pair_triangle (ht : VertexTransitive X) (e : V) (a : Pair p.radius)
    (v z : V) (o : CutWord X p R c) :
    triangle R (posPair ht e p a v z o) = ∑ l ∈ Ico 1 R,
      ∑ i ∈ Icc 1 (R-l), visit (p := p) (slotOrbit ht e p a v z) l o.2 i := by
  refine sum_by_gap R _ (fun l i => visit (p := p) (slotOrbit ht e p a v z) l o.2 i) ?_
  intro i j _ hi hj
  simp only [posPair,visit,show i+(j+1-i) = j+1 by omega]
  exact slotOrbit_at ht e a v z _ hi (by simpa using hj)

def trianglePrice (u r C : ℕ) (α : ℝ) := spreadFactor u r C * (3+decayCost (spreadRate α C))

theorem Selected.triangle_bound (s : Selected ht e p α ε H C u L b₀ w R)
    (hc : c.fits R) (a : Pair p.radius)
    (ht' : 0 ≤ t) (hd : best (walkMetric ht e p w) v v' ≤ exp (-t)) :
    (cutLaw ht e p R c w).mean (fun o => triangle R (posPair ht e p a v v' o)) ≤
      (R:ℝ) * trianglePrice u p.radius C α * exp (-(spreadRate α C * t)) := by
  have hp := spreadRate_pos s.plan.wide.alpha C
  have hf := spreadFactor_nn u p.radius C
  simp_rw [pair_triangle]
  rw [Law.sum]
  refine (sum_le_sum fun l hl => s.spread_gap hc (mem_Ico.mp hl).1 (mem_Ico.mp hl).2 a ht' hd).trans ?_
  rw [← Finset.mul_sum]
  have hh : ∑ l ∈ Ico 1 R, ((l:ℝ)+1)*decay (spreadRate α C) l ≤ 3+decayCost (spreadRate α C) := by
    refine le_trans ?_ (decay_sum hp R)
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
      fun _ _ _ => mul_nonneg (by positivity) (decay_pos _ _).le
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (R:ℝ)*spreadFactor u p.radius C *
    exp (-(spreadRate α C*t)))).trans_eq (by unfold trianglePrice; ring)

end LinearCycles.Pieces
end
