module

public import LinearCycles.TourVicinity
public import LinearCycles.TourMoments

/-! Count the vertices tested against a footprint. The two metric neighborhoods and the intervening end relation contribute separate factors. -/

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
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}
variable {I : Type} {U : Finset I} {z : I → V} {S : Finset V}
open ListChoice
variable {q q' : p.Choice} {a' : p.Entry} {o : p.Options a'} {w : V}
    (hm : TourMargins s.size)
open ListChoice.Lists
variable {K : ℕ}
open ListChoice.Scheme
variable {A : ℝ} {S₀ : Scheme V}

omit [Fintype V] in
theorem many_union {I : Type} {Z : Finset I} {f : I → Finset V}
    {b c : ℕ} (hz : Z.card ≤ b) (hf : ∀ x, (f x).card ≤ c) :
    (Z.biUnion f).card ≤ b*c := by
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => hf i).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hz

include he hm in
theorem close_count (hg : S₀.Geometry p.lists A) (hc : ChargeScale s.size)
    (hk : S₀.inflation s.size ≤ (s.size:ℝ)^K) (hd : 100*K ≤ d) (q : p.Choice) :
    (S₀.closeSet p.lists q).card ≤ s.size^F₀ := by
  let B (v : V) := S₀.vicinity v (4*S₀.height)
  have hh : ∀ v, (B v).card ≤ s.size^K :=
    vicinity_count (size_ge_one s) hg.order hg.volume hk
  have h : S₀.closeSet p.lists q ⊆
      (((p.lists.foot q).biUnion B).biUnion p.adjacent).biUnion B := by
    intro y hy
    obtain ⟨x,hx,v,z,hv,hz,hyz⟩ := (mem_filter.mp hy).2
    refine mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨v,mem_biUnion.mpr
      ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hv⟩⟩,?_⟩,
      mem_filter.mpr ⟨mem_univ _,(S₀.metric.symm z y).trans_le hyz⟩⟩
    apply mem_insert.mpr
    rcases hz with rfl|⟨a,h₁,h₂⟩
    · exact Or.inl rfl
    exact Or.inr (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩)
  refine (card_le_card h).trans ((many_union (many_union (many_union (p.square_card q) hh)
    (p.adjacent_count hm hc)) hh).trans ?_)
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by have := s.size_two; omega)
  have := he.second
  have := he.third
  omega

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
