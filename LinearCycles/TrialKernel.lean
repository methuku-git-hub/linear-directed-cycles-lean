module

public import LinearCycles.ExponentialEntry
public import LinearCycles.WalkTail

/-! For the explicitly sampled process, reduce the large-ball kernel
construction to the smoothing estimate at fixed final cut and the two list tests. -/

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
variable {γ ξ : ℝ} {A : ℕ → Window} {m : ℕ → ℕ}

def family (ht : VertexTransitive X) (e : V) (p : Plan) (A : ℕ → Window)
    (q : Edge X → ℝ) (R : ℕ) := trimmed ht e p R (A R) q

theorem smooth_average (hq : q ∈ domain (Edge X)) (h : ∀ j, average X q (cutAt ht e p R a q j) ≤ 1/10^6) :
    average X q (trimmed ht e p R a q) ≤ 1/10^6 := by
  let f := Tests.flat (Fin (a.right+1))
  have hh := blend_cost (cutAt ht e p R a q) f.nonneg hq
  refine hh.trans ((sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (h i) (f.nonneg _))).trans_eq ?_)
  rw [← Finset.sum_mul,f.norm,one_mul]

variable (h : Trial ht e p α ε H C u L b)
include h

theorem Trial.edge : Nonempty (Edge X) := by
  by_contra hn
  have hh (r : ℕ) (x : V) (hx : x ∈ relationBall X e r) : x = e := by
    induction r generalizing x with
    | zero => exact hx
    | succ r ih =>
      obtain ⟨y,hy,he⟩ := hx
      rcases he with rfl|he
      · exact ih _ hy
      exact False.elim (hn ⟨⟨(y,x),he⟩⟩)
  have hs : (LinearCycles.ball X (u^60) e).card ≤ 1 := by
    refine (card_le_card (t := {e}) ?_).trans (by simp)
    exact fun x hx => mem_singleton.mpr (hh _ _ (mem_ball _ _ _ |>.mp hx))
  rw [card_ball] at hs
  have he := h.ball
  linarith [one_le_exp_iff.mpr (by positivity : (0:ℝ) ≤ (u:ℝ)^40),
    show (Nat.card (relationBall X e (u^60)):ℝ) ≤ 1 by exact_mod_cast hs]

theorem Trial.kernel
    (hA : ∀ R, shortEnd u < R → (A R).short R)
    (htail : ∀ R, shortEnd u < R → m R < R)
    (hatom : ∀ R, u ≤ 4*R → 200*(2*(C:ℝ)+10) ≤ α*√(R:ℝ))
    (hg : γ ≤ 1/2)
    (hs : ∀ q R, Selected ht e p α ε H C u L b q R →
      ∀ j, average X q (cutAt ht e p R (A R) q j) ≤ 1/10^6)
    (hl : ∀ q R S, Selected ht e p α ε H C u L b q R →
      Selected ht e p α ε H C u L b q S → S ≤ R →
      let E := tailKernel ht e p q (m R)
      let F := family ht e p A q
      Guess E (F S) (target γ R) ξ ∨ Guess E (conv (F S) (F R)) (target γ R) ξ) :
    ∃ R K, u^40 ≤ 4*R ∧ R ≤ Pieces.limit V ∧ WalkScale X e R K γ ξ := by
  let := h.edge
  let F := family ht e p A
  obtain ⟨q,hq,j,hc⟩ := h.common (F := F) (fun _ _ _ => trimmed_stochastic _ _ _ _ _ _)
    (fun _ _ s => s.continuous_trimmed (Window.fits_short (hA _ s.live.1)))
    (fun _ _ s => smooth_average s.valid (hs _ _ s))
  have s := h.retained hq hc.selected
  have hx := htail _ s.live.1
  have hm (x y) : F q (len j) x y ≤ (target γ (len j))⁻¹ :=
    (s.trimmed_atom (hA _ s.live.1) x y).trans (price_exponential s.pos hg
      (hatom _ (h.plan.wide.linear.2.trans s.scale.1)))
  obtain ⟨K,hK⟩ := h.product (F := F q) hq hc (s.tail_st hx) (s.tail_span hx)
    (fun _ s' => s'.trimmed_span (Window.fits_short (hA _ s'.live.1))) hm
    (fun _ s' ht' => hl _ _ _ s s' ht')
  exact ⟨len j,K,s.scale.1,s.bound,hK⟩

end LinearCycles.Pieces
end
