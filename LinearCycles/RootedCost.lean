module

public import LinearCycles.CoreCharge
public import LinearCycles.CoreStrong

/-! The expected price of the actual first experiment at each mark set is bounded by the corresponding stationary exterior average for one constituent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}

def price (v : V) (D₂ F₀ : ℕ) (A : Finset (Place s.p × V)) (hf : ∀ b o, 0 ≤ f b o)
    (b : s.Core) :=
  scaled F₀ (rootedPrices b.sites (rooted b.sites v s.size) s.size D₂ (hf b)) A

theorem price_nonneg (v : V) (D₂ F₀ : ℕ) (A : Finset (Place s.p × V))
    (hf : ∀ b o, 0 ≤ f b o) (b : s.Core) :
    0 ≤ price v D₂ F₀ A hf b :=
  mul_nonneg (by unfold markFactor; positivity)
    (sum_nonneg fun _ _ => (rootedPrices b.sites (rooted b.sites v s.size)
      s.size D₂ (hf b) _).nonneg A)

theorem price_average (v : V) (D₂ F₀ : ℕ) (A : Finset (Place s.p × V))
    (hf : ∀ b o, 0 ≤ f b o) (i : s.Length) (h : s.long (len i.val)) :
    s.average (price v D₂ F₀ A hf) i h =
    markFactor s.size F₀^A.card * (Fintype.card V *
      (s.family i).rootMean s.size D₂ v A (fun g z => f ⟨i,h,g,z⟩)) := by
  have he (b : s.Core) : price v D₂ F₀ A hf b = markFactor s.size F₀^A.card *
      b.block.rootSum s.size D₂ b.frame v A (f b) :=
    congrArg (markFactor s.size F₀^A.card * ·)
      (b.block.sum_price (N := s.size) (D₂ := D₂) (B₀ := A) (g := b.frame) (v := v) (hf b))
  unfold average CoreFamily.rootMean exteriorMean
  simp_rw [he]
  have ha (a x : ℝ) : a * (markFactor s.size F₀^A.card * x) = markFactor s.size F₀^A.card * (a*x) :=
    mul_left_comm a _ x
  simp only [Law.mean,Finset.mul_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun z _ => ?_
  simp only [ha]

abbrev charge (v : V) (d D₂ : ℕ) (hf : ∀ b o, 0 ≤ f b o) :=
  Stage.rootWeights (s.lists v d) s.size D₂ v (fun k => hf (s.coreOf v d k))

namespace Network
variable (G : s.Network γ γ₀ τ ξ)

theorem price_bound (hf : ∀ b o, 0 ≤ f b o) (hb : 0 ≤ b)
    (hi : ∀ i h, s.average (price v D₂ F₀ A hf) i h ≤ b) (d : ℕ) :
    Stage.average (G.firstEvents v d) F₀ (charge v d D₂ hf) A ≤ 512 * arcRate γ₀ s.size * b :=
  G.core_charge (price_nonneg v D₂ F₀ A hf) hb hi v d

end Network
end Selection

end LinearCycles.Pieces
end
