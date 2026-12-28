module

public import LinearCycles.NeighborhoodMoment

/-! Weight assigned to an ordered pair of slots. Pairs in different metric components contribute zero. A polynomial majorant follows by completing the square. -/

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

def psi (t : ℝ) := exp (-(log (1+t))^2)

def affinity (W : Kernel V) (ω : ℝ) (x y : V) :=
  if 0 < best W x y then psi (ω * (-log (best W x y))) else 0

def softHits (W : Kernel V) (ω : ℝ) (U : Finset I) (z : I → V) (v : V) :=
  ∑ a ∈ U, affinity W ω (z a) v

def softCost (ω : ℝ) := exp 9 / ω^6

def shellIndex (W : Kernel V) (x y : V) := ⌊-log (best W x y)⌋₊+1

def shellLimit (W : Kernel V) :=
  (univ : Finset V).sup fun x => (univ : Finset V).sup (shellIndex W x)

omit [Fintype V] in
theorem affinity_nn (W : Kernel V) (ω : ℝ) (x y : V) : 0 ≤ affinity W ω x y := by
  unfold affinity psi
  split
  · exact (exp_pos _).le
  exact le_rfl

omit [Fintype V] in
theorem softHits_nn (W : Kernel V) (ω : ℝ) (U : Finset I) (z : I → V) (v : V) :
    0 ≤ softHits W ω U z v := sum_nonneg fun _ _ => affinity_nn _ _ _ _

theorem softCost_pos (hw : 0 < ω) : 0 < softCost ω := by unfold softCost; positivity

theorem psi_inverse (ht : 0 ≤ t) : psi t ≤ exp 9 / (1+t)^6 := by
  have hp : 0 < 1+t := by positivity
  have hh : (1+t)^6 = exp (6*log (1+t)) := by
    rw [show (6:ℝ) = (↑(6:ℕ)) by norm_num,exp_nat_mul,exp_log hp]
  rw [psi,hh,← exp_sub,exp_le_exp]
  nlinarith [sq_nonneg (log (1+t) - 3)]

theorem shell_mem (W : Kernel V) (x y : V) : shellIndex W x y ∈ Icc 1 (shellLimit W) :=
  mem_Icc.mpr ⟨Nat.succ_pos _,(le_sup (f := shellIndex W x) (mem_univ y)).trans
    (le_sup (f := fun a => (univ : Finset V).sup (shellIndex W a)) (mem_univ x))⟩

theorem shell_near (h : 0 < best W v v') : v' ∈ near W v (shellIndex W v v') := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← Real.le_log_iff_exp_le h]
  unfold shellIndex
  rw [Nat.cast_succ]
  linarith [Nat.lt_floor_add_one (-log (best W v v'))]

omit [Fintype V] in
theorem shell_affinity (hw : Light W) (hω : 0 < ω) (hω' : ω ≤ 1) (h : 0 < best W v v') :
    affinity W ω v v' ≤ softCost ω / (shellIndex W v v':ℝ)^6 := by
  have hd : 0 ≤ -log (best W v v') := neg_nonneg.mpr (log_nonpos h.le (hw.one _ _))
  have he : ω*(shellIndex W v v':ℝ) ≤ 1+ω*(-log (best W v v')) := by
    rw [shellIndex,Nat.cast_succ,mul_add,mul_one]
    linarith [mul_le_mul_of_nonneg_left (Nat.floor_le hd) hω.le]
  rw [affinity,ite_eq_left h,softCost,div_div]
  refine (psi_inverse (mul_nonneg hω.le hd)).trans ?_
  have hh : 0 < (shellIndex W v v':ℝ) := by unfold shellIndex; positivity
  rw [← mul_pow]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (pow_le_pow_left₀ (by positivity) he _)

end LinearCycles.Pieces
end
