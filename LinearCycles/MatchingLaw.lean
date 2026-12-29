module

public import LinearCycles.MatchingOptions
public import LinearCycles.StationCount
public import LinearCycles.IndependentLoad

/-! The chance that a fixed turn becomes eligible is bounded by the number of its candidate cells divided by the number of disjoint matchings. -/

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
namespace Staged
open Equiv
variable {G hs} (m : G.Staged hs)
open Cascade
variable {q : Turn V} (j : V → Fin (options s.size))

def choiceLaw (_ : V) : Law (Fin (options s.size)) := by
  let : Nonempty (Fin (options s.size)) := ⟨⟨0,m.scales.many.1⟩⟩
  exact Tests.flat _

theorem choice_mass (a : V) (l : Fin (options s.size)) :
    (m.choiceLaw a).mass l = (options s.size:ℝ)⁻¹ := by
  simp [choiceLaw,Tests.flat]

theorem chance (q : Turn V) :
    (m.choiceLaw q.1.2).prob (fun l => l ∈ m.indices q) ≤ 200*10^10/offerSize s.size := by
  rw [prob_sum]
  simp only [m.choice_mass,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hi : ((m.indices q).card:ℝ) ≤ 10^10 := by exact_mod_cast m.index_count q
  have hp : 0 < offerSize s.size := zero_lt_one.trans_le G.scales.offers.1
  have hn : 0 < (options s.size:ℝ) := Nat.cast_pos.mpr m.scales.many.1
  rw [← div_eq_mul_inv,div_le_div_iff₀ hn hp]
  exact (mul_le_mul hi m.scales.many.2 hp.le (by norm_num)).trans_eq (by ring)

theorem eligible_at (h : q ∈ m.eligible j) : q ∈ m.turnsAt q.1.2 := by
  obtain ⟨i,hi,hq⟩ := m.mem_indices ((m.indexed j).mp h)
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(m.station_ok _ _ hq).symm⟩,hq⟩

end Staged


end Network
end Selection

end LinearCycles.Pieces
end
