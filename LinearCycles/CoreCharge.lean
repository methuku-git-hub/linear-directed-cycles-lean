module

public import LinearCycles.CoreIndex
public import LinearCycles.PreparedCores
public import LinearCycles.PoolPositive

/-! The actual arc and seed experiment counts occurrences of rooted cores. The degree bound controls its forecasts and a single constituent estimate controls the opening average. -/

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
abbrev Keys (v : V) (d : ℕ) := Config V (s.Row v d)
abbrev coreOf (v : V) (d : ℕ) (k : s.Keys v d) := s.atRow v d k.2.1 k.2.2
def lists (v : V) (d : ℕ) (k : s.Keys v d) := (s.coreOf v d k).sites
def marks (v : V) (d : ℕ) (k : s.Keys v d) := rooted (s.lists v d k) v s.size
def domainSlots := coreSlots s.p s.size 1 0

theorem core_strong (k : s.Keys v d) :
    (s.lists v d k).strong s.size d v := k.2.2.property

theorem core_prepared (hs : Sites.Scale (s.p.radius+3) D₂ s.size) (k : s.Keys v d) :
    (s.lists v d k).Prepared (s.p.radius+3) D₂ s.size :=
  (s.coreOf v d k).block.prepared (s.live _) hs (s.length_le _) _

theorem families (hs : Sites.Scale (s.p.radius+3) D₂ s.size) (v : V) (d : ℕ) :
    Families s.domainSlots (s.lists v d) (s.marks v d) s.size := by
  refine ⟨?_,fun k => ?_,fun _ _ => rooted_sub _ _ _ _⟩
  · rw [domainSlots,coreSlots,card_product,card_univ,Fintype.card_fin,Nat.card_Ico,sq]
    have hu : s.p.radius+3 ≤ s.size :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by have := hs.large; omega)
    exact Nat.mul_le_mul (by omega) hu
  let b := s.coreOf v d k
  refine (FitsCore.inside b.bounds s.p).trans ?_
  intro a ha
  obtain ⟨⟨hl,hu⟩,hh⟩ := (mem_product.mp ha).imp_left (fun h => mem_Ico.mp h)
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨hl,lt_of_lt_of_le hu (Nat.sub_le_sub_right (s.length_le _) _)⟩,hh⟩

namespace Network
variable {s} (G : s.Network γ γ₀ τ ξ)

def weight := arcWeight G.T G.Z e

def firstEvents (v : V) (d : ℕ) : Events G.law (s.Keys v d) :=
  events s.turn.paths G.rates G.Z G.weight G.T (s.Row v d) G.normalized

theorem partners (v : V) (d : ℕ) {x : Draw X s.turn.Ω}
    (hx : sparse G.Z (degreeScale s.size) x) (J : ℕ → Coordinate V) (n : ℕ) :
    Stage.partners (G.firstEvents v d) J n s.size x := by
  rw [← G.scales.degree] at hx
  exact arc_partners s.turn.paths G.frame G.rates G.normalized G.at_least (s.rows v d)
    hx G.scales.large J n

theorem core_charge {f : s.Core → ℝ} (hf : ∀ z, 0 ≤ f z) (hb : 0 ≤ b)
    (hi : ∀ i h, s.average f i h ≤ b) (v : V) (d : ℕ) :
    (∑ k : s.Keys v d, f (s.coreOf v d k) *
      (Law.independent G.law).mean ((G.firstEvents v d).value k)) ≤ 512 * arcRate γ₀ s.size * b := by
  refine (event_charge s.turn.paths G.frame G.exclude G.rates
    (fun z i => f (s.atRow v d z i)) (fun _ _ => hf _) G.normalized).trans ?_
  refine (mul_le_mul_of_nonneg_left (core_bill hf hb hi v d)
    (mul_nonneg (by norm_num) G.scales.positive.le)).trans_eq ?_
  ring

end Network
end Selection

end LinearCycles.Pieces
end
