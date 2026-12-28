module

public import LinearCycles.EligibleLengths
public import LinearCycles.Junction
public import LinearCycles.UnboundedScales

/-! A common selected length supplies the volume and radius bounds for
the product, leaving the individual endpoint and list estimates explicit. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}

def walkRange (p : Plan) (R : ℕ) := R*(p.radius+1)

variable (s : Selected ht e p α ε H C u L b q R)
include s

theorem Selected.range : walkRange p R + walkRange p R + walkRange p R ≤ R^4 := by
  have hu := s.plan.wide.pos
  have hl := s.scale.2
  have hs : u^60 ≤ 16*R^2 := by
    calc
      _ ≤ u^80 := Nat.pow_le_pow_right hu (by decide)
      _ = (u^40)^2 := by rw [← pow_mul]
      _ ≤ (4*R)^2 := Nat.pow_le_pow_left s.scale.1 _
      _ = _ := by ring
  have he : 1 ≤ R^2 := one_le_pow₀ (by omega)
  have hr : 51*R^2 ≤ R^3 := by
    rw [pow_succ' R 2]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold walkRange
  rw [s.plan.radius,← mul_add,← mul_add,pow_succ' R 3]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Selected.volume : growth (undirected X) e (100*R^4) ≤ (R:ℝ)^7 := by
  have hr : (10:ℝ)^5 < R := by exact_mod_cast s.scale.2
  have hn : (1:ℝ) ≤ R := by linarith
  have hd : log 2 + growth X e 1 ≤ 7*R := by
    linarith [s.degree,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (growth_degree ht e _).trans ?_
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) ?_
  have he : (700:ℝ) ≤ (R:ℝ)^2 := by linarith [le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0)]
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (R:ℝ)^5)]

theorem Selected.price : 100 ≤ (R:ℝ)^7 := by
  have hr : (10:ℝ)^5 < R := by exact_mod_cast s.scale.2
  exact le_trans (by linarith : 100 ≤ (R:ℝ))
    (le_self_pow₀ (by linarith) (by decide))

omit s

variable {F : ℕ → Kernel V} {j : Candidate V u} {E : Kernel V} {γ ξ : ℝ}

def target (γ : ℝ) (R : ℕ) := exp ((R:ℝ)^γ)

theorem Trial.product (h : Trial ht e p α ε H C u L b) (hq : q ∈ domain (Edge X))
    (hc : Chosen X len (lengthMass ht e p C u q) (fun i => F (len i)) j)
    (he : Stochastic X E) (hs : Span X (walkRange p (len j)) E)
    (hf : ∀ S, Selected ht e p α ε H C u L b q S → Span X (walkRange p S) (F S))
    (hm : ∀ a b, F (len j) a b ≤ (target γ (len j))⁻¹)
    (hg : ∀ S, Selected ht e p α ε H C u L b q S → S ≤ len j →
      Guess E (F S) (target γ (len j)) ξ ∨
        Guess E (conv (F S) (F (len j))) (target γ (len j)) ξ) :
    ∃ K, WalkScale X e (len j) K γ ξ := by
  have hj := h.retained hq hc.selected
  refine ⟨_,hc.diffuse e he (one_le_pow₀ hj.pos) hj.range hj.price (exp_pos _) hj.volume
    ?_ hs hm ?_⟩
  · intro i hi a b hab
    exact (hf _ (h.retained hq hi) a b hab).mono (Nat.mul_le_mul_right _ (hc.last i hi))
  exact fun i hi => hg _ (h.retained hq hi) (hc.last i hi)

end LinearCycles.Pieces
end
