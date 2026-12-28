module

public import LinearCycles.SuccessBill

/-! Reduce the middle-vertex estimate to the two costs of joins that decrease the weight. All passing joins, including those with a predecessor only on the artificially tagged word, are included. -/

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

def BrokenCover (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (U : V → Finset V) (t : ℕ) (A : Charge X p) (B : GuessCost X p) :=
  ∀ (g : Aut X) (i : ℕ) (x r y : List (Letters X p)),
    t^2 ≤ i → r.length ≤ t → x.length = i+1-r.length →
    ¬ intact ht e p w J x r y → hitList ht e g U x (r++y) ≤ A i x r y + B g i x r y

theorem BrokenCover.cover (h : BrokenCover ht e p w J U t A₀ B₀)
    (hA : ∀ i x r y, 0 ≤ A₀ i x r y) (hB : ∀ g i x r y, 0 ≤ B₀ g i x r y) (R : ℕ) :
    Covers ht e U t (fun i x r y => A₀ i x r y + noPrior ht e p w J R t i x r y)
      (fun g i x r y => B₀ g i x r y + successful ht e p w J R t U g i x r y) := by
  intro g i x r y hi hr hx
  dsimp only
  have h₁ : 0 ≤ noPrior ht e p w J R t i x r y := noPrior_nn _ _ _ _ _
  have h₂ : 0 ≤ successful ht e p w J R t U g i x r y := successful_nn _ _ _ _ _
  by_cases hw : intact ht e p w J x r y
  · by_cases hp : successAt ht e p w J R t i x r y
    · rw [successful,ite_eq_left ⟨hw,hp⟩]
      linarith only [h₁,hA i x r y,hB g i x r y]
    have hh : noPrior ht e p w J R t i x r y = 1 := by
      unfold successAt at hp
      rw [noPrior,afterJoin,ite_eq_left hw,Cuts.missing,ite_eq_right hp]
    have hl : hitList ht e g U x (r++y) ≤ 1 := by unfold hitList inList; split <;> norm_num
    linarith only [hl,hh,hA i x r y,hB g i x r y,h₂]
  linarith only [h g i x r y hi hr hx hw,h₁,h₂]

theorem Selected.passing_joins (s : Selected ht e p α ε H C u L b w R)
    (ht' : 10^24 ≤ (t:ℝ)) (hp : 0 < J.val)
    (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (j : Fin ((powers t).right+1)) (hg : g • e = e)
    (hb : (model ht e p w).Before ε S) (hn : n < S) (hi : (powers t).left+1 ≤ n)
    (hen : (model ht e p w).Envelope P G I v) (hv : ∀ m ∈ I, 0 ≤ v m)
    (hc : ∑ m ∈ I, v m ≤ (t:ℝ)) (hc' : (∑ m ∈ I, v m)*(joinCost p J)^2 ≤ (t:ℝ))
    (hr : ∀ r, (G r).length ≤ t)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (hd : d ≤ exp t)
    (h : BrokenCover ht e p w J U t A₀ B₀) (hA : ∀ i x r y, 0 ≤ A₀ i x r y)
    (hB : ∀ g i x r y, 0 ≤ B₀ g i x r y)
    (h₂ : bill ht e p w R (powers t) j g P G (freeMean (model ht e p w) A₀) ≤ f)
    (h₃ : bill ht e p w R (powers t) j g P G (fun i r y =>
      paidMean ht e (model ht e p w) n t h₀ B₀ i r.length r y) ≤ f') :
    (cutLaw ht e p R (powers t) w).mean (fun z => P.mean (fun r =>
      (model ht e p w).keptAvg n (fun x => hitList ht e h₀ U x (G r ++ rotated g j z)))) ≤
        1/(t:ℝ)^85 + 2*((f + 2/(t:ℝ)^9) + (f' + 1/(t:ℝ)^9)) := by
  refine (h.cover hA hB R).mean (fun _ _ _ _ => add_nonneg (hA _ _ _ _) (noPrior_nn _ _ _ _ _))
    hb s.plan.bounds.small hn hi hr (s.early_mean ht' hs hl) ?_ ?_
  · unfold bill
    simp only [free_add,Law.plus]
    exact add_le_add h₂ (s.noPrior_bill J hp ht' hs hl j hg hen hv hc')
  unfold bill
  simp only [paid_add,Law.plus]
  exact add_le_add h₃ (s.success_bill ht' hp hs hl j hg hb hn hen hv hc hu hd)

end LinearCycles.Pieces
end
