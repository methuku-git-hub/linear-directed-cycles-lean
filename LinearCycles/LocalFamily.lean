module

public import LinearCycles.SupportChoice
public import LinearCycles.Region

/-! Finite families of events supported near specified locations in the underlying graph. A size parameter controls both the count and the failure exponent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}

structure Family (V : Type) {ι : Type} (Ω : ι → Type) where
  Id : Type
  [finite : Fintype Id]
  size : Id → ℕ
  centers : Id → Finset V
  bad : Id → (∀ i, Ω i) → Prop

attribute [instance] Family.finite

def region (X : Digraph V) (r : ℕ) (o : ι → V) (S : Finset V) :=
  univ.filter fun i => Near X (50*r) S (o i)

namespace Family
variable (F G : Family V Ω)

def close (X : Digraph V) (r : ℕ) (v : V) :=
  univ.filter fun i => Near X (100*r) (F.centers i) v

structure Bounds (X : Digraph V) (r : ℕ) (o : ι → V) (L H : ℝ) : Prop where
  positive : ∀ i, 0 < F.size i
  length : ∀ i, (F.centers i).card ≤ F.size i
  reads : ∀ i, ReadsOn P (region X r o (F.centers i)) (F.bad i)
  number : ∀ v n, (((F.close X r v).filter (fun i => F.size i = n)).card:ℝ) ≤ exp (L*n)
  rare : ∀ i, (independent P).prob (F.bad i) ≤ exp (-H*F.size i)

def pass (x : ∀ i, Ω i) := ∀ i, ¬ F.bad i x

theorem choose (h : F.Bounds P X r o L H) (hl : 0 ≤ L) (hh : L+5 ≤ H) :
    ∃ x, (independent P).mass x ≠ 0 ∧ F.pass x := by
  refine supported_choice P F.size L hl F.bad (fun i => region X r o (F.centers i))
    h.reads F.centers (F.close X r) ?_ h.positive h.length h.number
    (fun i => (h.rare i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hh) (Nat.cast_nonneg _))))
  intro i j _ he
  apply disjoint_left.mpr
  intro k hi hj
  obtain ⟨v,hv,hu⟩ := (mem_filter.mp hi).2
  exact he v hv (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hj).2).chain
    (reverse_underlying hu) (by omega)⟩)

abbrev join : Family V Ω where
  Id := F.Id ⊕ G.Id
  size := Sum.elim F.size G.size
  centers := Sum.elim F.centers G.centers
  bad := Sum.elim F.bad G.bad

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem pass_join (x : ∀ i, Ω i) : (F.join G).pass x ↔ F.pass x ∧ G.pass x := by
  refine ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,?_⟩
  rintro ⟨hf,hg⟩ (i|i)
  · exact hf i
  exact hg i

end Family

end LinearCycles.Law
end
