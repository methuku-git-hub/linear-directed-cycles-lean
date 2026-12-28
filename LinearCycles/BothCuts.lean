module

public import LinearCycles.SideSum

/-! Split at the two exterior ends of an interval extending from the free word to the terminal word. -/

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
variable {J : p.sizes} {z' : List (Letters X p)}

def bothCuts (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (U : V → Finset V) (g : Aut X) (j n N : ℕ) (x r y : List (Letters X p)) :=
  pricePair ht e p w N U (g * frame ht e (x.take j)) (x.drop j) r (y.take n) (y.drop n)

theorem both_nn (j n N : ℕ) (x r y : List (Letters X p)) :
    0 ≤ bothCuts ht e p w U g j n N x r y := pair_price_nn _ _ _ _ _ _ _ _ _ _ _

theorem Selected.both_cuts (s : Selected ht e p α ε H C u L b w R)
    (hj : j < l) (hl : l < R) (hm : m < R) (hn' : 0 < n) (hn : n ≤ k) (hk : k < R)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (g : Aut X) (N : ℕ) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m fun r =>
      D.keptAvg k (bothCuts ht e p w U g j n N x r)) ≤ 16*d := by
  let D := model ht e p w
  let F := fun (a : List (Letters X p)) => pricePair ht e p w N U (g*frame ht e a)
  let G := fun a x => D.keptAvg m fun r => D.keptAvg k fun y => F a x r (y.take n) (y.drop n)
  have hF (a x r y z) : 0 ≤ F a x r y z := pair_price_nn _ _ _ _ _ _ _ _ _ _ _
  have hG (a x) : 0 ≤ G a x := D.kept_nn _ fun _ => D.kept_nn _ fun _ => hF _ _ _ _ _
  have hc (a) : D.keptAvg (l-j) (G a) ≤ 2*(4*d) := by
    have hh := s.pair_total (by omega : 0 < l-j) (by omega) hm hn' (by omega)
      (by omega : k-n < R) hu (g*frame ht e a) N
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    rw [← D.kept_scale]
    refine D.kept_mono fun x _ => ?_
    rw [← D.kept_scale]
    exact D.kept_mono fun r _ =>
      D.kept_parts s.advance.1 s.plan.bounds.small hk hn (hF a x r)
  refine le_trans (D.kept_parts s.advance.1 s.plan.bounds.small hl hj.le hG) ?_
  exact (mul_le_mul_of_nonneg_left (D.kept_le (s.advance.1 j (by omega)).1
    (fun a _ => hc a)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end LinearCycles.Pieces
end
