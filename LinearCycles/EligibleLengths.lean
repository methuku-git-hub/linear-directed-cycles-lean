module

public import LinearCycles.ContinuousStop

/-! Discard lengths below the forced lower threshold at zero cost.
All orbit parameters use the same finite set of candidates. -/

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
variable {F : (Edge X → ℝ) → ℕ → Kernel V}

abbrev Candidate (V : Type) [Fintype V] (u : ℕ) :=
  {i : Fin (limit V) // shortEnd u ≤ i.val}

def len (k : Candidate V u) := k.val.val + 1

theorem len_inj : Function.Injective (len (V := V) (u := u)) :=
  fun _ _ he => Subtype.ext (Fin.ext (Nat.succ.inj he))

def lengthMass (ht : VertexTransitive X) (e : V) (p : Plan) (C u : ℕ) (q : Edge X → ℝ)
    (k : Candidate V u) := stop (chance ht e p C q) k.val.val

def cutFamily (u : ℕ) (F : (Edge X → ℝ) → ℕ → Kernel V) (q : Edge X → ℝ)
    (k : Candidate V u) := F q (len k)

theorem mass_nonneg (k : Candidate V u) : 0 ≤ lengthMass ht e p C u q k :=
  mul_nonneg (survive_mem (fun _ => chance_bounds _) _).1 (chance_bounds _).1

variable (h : Trial ht e p α ε H C u L b)
include h

theorem Trial.total (hq : q ∈ domain (Edge X)) : ∑ k, lengthMass ht e p C u q k = 1 := by
  let f (i : Fin (Pieces.limit V)) := stop (chance ht e p C q) i.val
  let a (i : Fin (Pieces.limit V)) := shortEnd u ≤ i.val
  have hh := Fintype.sum_subtype_add_sum_subtype a f
  have he : (∑ i : {i // ¬a i}, f i.val) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_contra hn
    exact i.property (Nat.le_of_lt_succ (h.select hq hn).live.1)
  rw [he,add_zero] at hh
  exact hh.trans (h.norm hq)

theorem Trial.retained (hq : q ∈ domain (Edge X)) {k : Candidate V u}
    (hk : Retain (lengthMass ht e p C u q) len k) :
    Selected ht e p α ε H C u L b q (len k) := by
  have hp : 0 < len k := Nat.succ_pos _
  exact h.select hq (lt_of_lt_of_le (by positivity : (0:ℝ) < 1/(len k:ℝ)^2) hk).ne'

theorem Trial.common [Nonempty (Edge X)]
    (hs : ∀ q ∈ domain (Edge X), ∀ k : Candidate V u, Stochastic X (F q (len k)))
    (hc : ∀ q R, Selected ht e p α ε H C u L b q R → ∀ a b,
      ContinuousWithinAt (fun w => F w R a b) (domain (Edge X)) q)
    (ha : ∀ q R, Selected ht e p α ε H C u L b q R → average X q (F q R) ≤ 1/10^6) :
    ∃ q ∈ domain (Edge X), ∃ j,
      Chosen X len (lengthMass ht e p C u q) (cutFamily u F q) j := by
  refine common_length len_inj (fun k => h.plan.floor.trans (Nat.lt_succ_of_le k.property))
    _ _ (fun _ _ k => mass_nonneg k) (fun _ hq => h.total hq) hs ?_ ?_
  · intro k a b
    exact dilute (h.mass_cont k.val.val) (fun q hq => by
      have ht' := hs q hq k
      exact ⟨ht'.nonneg _ _,(single_le_sum (fun z _ => ht'.nonneg a z)
        (mem_univ b)).trans_eq (ht'.row a)⟩)
      (fun q hq hy => hc q _ (h.select hq hy) a b)
  · exact fun q hq k hy => ha q _ (h.select hq hy)

end LinearCycles.Pieces
end
