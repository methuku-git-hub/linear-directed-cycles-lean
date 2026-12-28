module

public import LinearCycles.SpendBill
public import LinearCycles.TaxRow

/-! A nonnegative endpoint test costs at most twice its counting sum times the exponential score factor, when weighted by the tag tax. -/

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

theorem Selected.taxed_test (s : Selected ht e p α ε H C u L b w R)
    (hk : 0 < k) (hk' : k < R) (g : Aut X) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    let D := model ht e p w
    D.keptAvg k (fun x => exp (-D.tax x) * f (g • endpoint ht e x)) ≤
      2*exp (-p.score k) * ∑ v, f v := by
  let D := model ht e p w
  have h (x : List (Letters X p)) : weight D.test x * (exp (-D.tax x) * f (g • endpoint ht e x)) =
      ∑ v, atEnd D.last D.taxed v x * f (g • v) := by
    simp only [atEnd,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,taxed,mul_assoc]
    rfl
  have hp := (s.advance.1 k hk').1
  change (avg D.law k (fun x => weight D.test x * (exp (-D.tax x) * f (g • endpoint ht e x)))) /
    D.sigma k ≤ _
  simp_rw [h]
  rw [avg_sum D.law k univ (fun v x => atEnd D.last D.taxed v x * f (g • v)),
    div_le_iff₀ hp,Finset.mul_sum,Finset.sum_mul]
  have he : (∑ v, 2*exp (-p.score k) * f v * D.sigma k) =
      ∑ v, 2*exp (-p.score k) * f (g • v) * D.sigma k :=
    (Fintype.sum_equiv g.val _ _ fun _ => rfl).symm
  rw [he]
  refine sum_le_sum fun v _ => ?_
  rw [avg_scale_right]
  have hh := D.taxed_row (s.ready s.valid).tax s.advance.1 s.plan.bounds.small
    (s.ready s.valid).one hk hk' v
  refine (mul_le_mul_of_nonneg_right hh (hf (g • v))).trans_eq ?_
  rw [show D.score = p.score from rfl]
  ring

omit [Fintype V] in
theorem inList_nn (U : V → Finset V) (v b : V) : 0 ≤ inList U v b := by
  unfold inList
  split <;> norm_num

theorem inList_sum (U : V → Finset V) (b : V) : ∑ v, inList U v b = ((U b).card:ℝ) := by
  unfold inList
  rw [← sum_filter,show univ.filter (fun v => v ∈ U b) = U b by ext; simp]
  simp

def backList (K : Kernel V) (U : V → Finset V) (a v : V) :=
  ∑ b, K a b * inList U v b

theorem back_nn (hk : Stochastic X K) (U : V → Finset V) (a v : V) : 0 ≤ backList K U a v :=
  sum_nonneg fun b _ => mul_nonneg (hk.nonneg a b) (inList_nn U v b)

theorem back_cap (hk : Stochastic X K) (hu : ∀ b, ((U b).card:ℝ) ≤ d) (a : V) :
    ∑ v, backList K U a v ≤ d := by
  unfold backList
  rw [sum_comm]
  refine le_trans (b := ∑ b, K a b * d) (sum_le_sum fun b _ => ?_) ?_
  · rw [← Finset.mul_sum,inList_sum]
    exact mul_le_mul_of_nonneg_left (hu b) (hk.nonneg _ _)
  rw [← Finset.sum_mul,hk.row,one_mul]

end LinearCycles.Pieces
end
