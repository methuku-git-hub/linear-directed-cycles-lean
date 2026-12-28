module

public import LinearCycles.WordSample
public import LinearCycles.WalkTail
public import LinearCycles.EndpointAverage

/-! Identify the middle-vertex list sum with the mean of a test on a retained word followed by an independent word. -/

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

theorem kept_endpoint (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (g : Aut X) (n : ℕ) (f : V → ℝ) :
    (model ht e p w).keptAvg n (fun x => f (g • endpoint ht e x)) =
      ∑ v, tailKernel ht e p w n (g • e) v * f v := by
  rw [keptAvg,moved_avg,sum_div]
  simp only [tailKernel,transition,div_mul_eq_mul_div]

omit [Fintype V] in
theorem mean_kept (D : Model A V) (P : Law T) (n : ℕ) (f : T → List A → ℝ) :
    P.mean (fun z => D.keptAvg n (f z)) =
      D.keptAvg n (fun x => P.mean fun z => f z x) := by
  simp only [keptAvg,div_eq_mul_inv,P.scale_right]
  rw [exchange_avg P D.law n (fun z x => weight D.test x * f z x)]
  simp only [P.scale]

def inList (U : V → Finset V) (v b : V) : ℝ := if v ∈ U b then 1 else 0

def hitList (ht : VertexTransitive X) (e : V) (g : Aut X) (U : V → Finset V)
    {p : Plan} (x y : List (Letters X p)) :=
  inList U (g • endpoint ht e x) (g • endpoint ht e (x++y))

theorem list_sum (K K' : Kernel V) (a : V) (U : V → Finset V) :
    ∑ v, K a v * ∑ b, K' v b * inList U v b = ∑ b, ∑ v ∈ U b, K a v * K' v b := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← show univ.filter (fun v => v ∈ U b) = U b by ext; simp]
  simp only [sum_filter,inList,mul_ite,mul_one,mul_zero]

theorem Samples.list_mean (h : Samples ht e p P G K)
    (w : Edge X → ℝ) (g : Aut X) (U : V → Finset V) (n : ℕ) :
    P.mean (fun z => (model ht e p w).keptAvg n (fun x => hitList ht e g U x (G z))) =
      ∑ b, ∑ v ∈ U b, tailKernel ht e p w n (g • e) v * K v b := by
  rw [mean_kept,← list_sum,← kept_endpoint]
  refine kept_congr _ fun x _ => ?_
  simp only [hitList,endpoint_append,← mul_smul]
  simpa only [endpoint,← mul_smul] using h (g * frame ht e x) (inList U (g • endpoint ht e x))

theorem Samples.guess (h : Samples ht e p P G K)
    (hh : ∀ (g : Aut X) (U : V → Finset V), (∀ b, ((U b).card:ℝ) ≤ d) →
      P.mean (fun z => (model ht e p w).keptAvg n (fun x => hitList ht e g U x (G z))) ≤ ξ) :
    Guess (tailKernel ht e p w n) K d ξ := by
  intro a U hu
  have hi := hh (shift ht e a) U hu
  rw [h.list_mean,shift_eq] at hi
  exact hi

end LinearCycles.Pieces
end
