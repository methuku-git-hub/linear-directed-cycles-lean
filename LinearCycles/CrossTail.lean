module

public import LinearCycles.CrossLayouts

/-! Uniform sum over all lengths and offsets of a geometric loss. The fourth power pays for three offsets and the cost of the local test. -/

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
variable {j₁ : Fin ((cutWindow B R).right+1)}
open Geometry
variable {Y₀ : List (Letters X p) → V} {S₀ : List (Letters X p) → Finset V}
variable {i₀ : Pair p.radius}
variable {A : Type} [Fintype A] {Q : Law A} {G' : A → List (Letters X p)}
variable {l₁ l₂ l₃ : ℕ}
variable {v₁ : Bool × ℕ × ℕ × ℕ}

def crossHalf (α : ℝ) (C B : ℕ) := crossAlpha α C B / 2

def tailFactor (C B : ℕ) (δ : ℝ) := 30720*localFactor C B*(1000/δ)^3

theorem tailFactor_nonneg (C B : ℕ) (h : 0 ≤ d) : 0 ≤ tailFactor C B d := by
  unfold tailFactor localFactor
  positivity

theorem crossHalf_bounds (C B : ℕ) (ha : 0 < α) (hu : α ≤ 1) :
    0 < crossHalf α C B ∧ crossHalf α C B ≤ 1 := by
  unfold crossHalf
  constructor <;> linarith [cross_pos C B ha,cross_le C B ha.le]

theorem sixth_decay (hd : 0 < d) (hn : 1 ≤ n) (hm : m ≤ n) :
    exp (-(2*d*n)/1000) ≤ exp (-(d*m)/1000) * (720/(d*n/1000)^6) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu := pow_div_factorial_le_exp (d*n/1000) (by positivity) 6
  norm_num [Nat.factorial] at hu
  have hv : exp (-(d*n)/1000) ≤ 720/(d*n/1000)^6 := by
    rw [neg_div,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hd.le]

def geometryBudget (p : Plan) (α : ℝ) (C B : ℕ) :=
  let δ := crossHalf α C B
  tailFactor C B δ * tailCharge δ p.cutoff ((p.radius+3)^2)

theorem layout_cost (ha : 0 < α) (hn : 1 ≤ n) (hm : p.cutoff ≤ n) (C B R : ℕ) :
    ((layouts R n).card:ℝ)*(2*crossCost p α C B n) ≤
      geometryBudget p α C B * (1/(n:ℝ)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (↑(layouts R n).card:ℝ) ≤ 2*((n:ℝ)+1)^3 := by exact_mod_cast layout_card R n
  let δ := crossHalf α C B
  have hd : 0 < δ := half_pos (cross_pos C B ha)
  have he : crossAlpha α C B = 2*δ := by unfold δ crossHalf; ring
  have hf : 0 ≤ localFactor C B := by linarith [factor_big C B]
  have hv := sixth_decay hd hn hm
  have hu : (n:ℝ)+1 ≤ 2*n := by linarith
  unfold crossCost probeCost slotPrice
  rw [he]
  let J : ℝ := ↑((p.radius+3)^2:ℕ)
  have hj : 0 ≤ J := Nat.cast_nonneg _
  refine le_trans (b := 2*(2*(n:ℝ))^3 *
    (2*(2*(localFactor C B*(2*n)*(J*8*(exp (-(δ*p.cutoff)/1000)*(720/(δ*n/1000)^6))))))) ?_ ?_
  · have hh' := hh.trans (show 2*((n:ℝ)+1)^3 ≤ 2*(2*(n:ℝ))^3 by gcongr)
    gcongr
  unfold geometryBudget tailFactor tailCharge
  change _ ≤ 30720*localFactor C B*(1000/δ)^3 *
    (J*24*(1000/δ)^3*exp (-(δ*p.cutoff)/1000)) * (1/(n:ℝ)^2)
  exact le_of_eq (by field_simp; ring)

end LinearCycles.Pieces
end
