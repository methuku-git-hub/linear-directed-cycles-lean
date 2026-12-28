module

public import LinearCycles.Route

/-! A uniform automorphism gives a symmetric profile. Mass transport
then bounds the total expected number of visits through each vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {t : ℕ} {K : Kernel V} {G : V → Kernel V} {m : ℝ}

def flat (A : Type) [Fintype A] [Nonempty A] : Law A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := by positivity
  norm := by simp [Fintype.card_ne_zero]

def profile (X : Digraph V) (t : ℕ) (z u v : V) : ℝ :=
  (flat (GroupOf X)).prob fun g => z ∈ routeSet X t g u v

theorem profile_sym (X : Digraph V) (t : ℕ) : Sym3 X (profile X t) := by
  intro a z u v
  let h : GroupOf X := ⟨a.toEquiv,a.map_arc⟩
  change profile X t (h • z) (h • u) (h • v) = profile X t z u v
  rw [profile,profile,prob_sum,prob_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  by_cases hg : g • h • z ∈ route X t (g • h • u) (g • h • v) <;>
    simp [routeSet,mul_smul,flat,hg]

theorem profile_size (X : Digraph V) (t : ℕ) (u v : V) :
    (∑ z, profile X t z u v) ≤ (t:ℝ) + 1 := by
  simp only [profile,prob,← Law.sum]
  rw [← (flat (GroupOf X)).mean_const ((t : ℝ)+1)]
  apply Law.mono
  intro g
  let L := route X t (g • u) (g • v)
  have he : (∑ z, if z ∈ routeSet X t g u v then (1:ℝ) else 0) =
      ∑ z, if z ∈ L.toFinset then (1:ℝ) else 0 := by
    refine Fintype.sum_equiv g.val _ _ fun z => ?_
    by_cases hz : g • z ∈ route X t (g • u) (g • v) <;>
      simp [routeSet,L,show g.val z = g • z from rfl,hz]
  rw [he,← sum_filter]
  have hh : (univ.filter fun z => z ∈ L.toFinset) = L.toFinset := by ext; simp
  rw [hh,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (List.toFinset_card_le L).trans (route_len X t (g • u) (g • v))

theorem site_bound (ht : VertexTransitive X) (hk : Stochastic X K)
    (hs : Sym3 X G) (hg : ∀ u v, (∑ z, G z u v) ≤ m) (z : V) :
    ∑ u, ∑ v, K u v * G z u v ≤ m := by
  let U : Triple V := fun z u v => K u v * G z u v
  have hi : Sym3 X U := by intro a b c d; simp only [U,hk.inv,hs a]
  change row (left U) z ≤ m
  rw [hi.left.balance ht z z]
  change (∑ a, ∑ v, U a z v) ≤ m
  rw [sum_comm]
  calc
    _ ≤ ∑ v, K z v * m := by
      refine sum_le_sum fun v _ => ?_
      simp only [U,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hg _ _) (hk.nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul,hk.row,one_mul]

theorem profile_traffic (ht : VertexTransitive X) (hk : Stochastic X K) (hm : (t:ℝ)+1 ≤ m) :
    Traffic K (profile X t) m := by
  have hg (u v) := (profile_size X t u v).trans hm
  exact ⟨fun _ _ _ => (prob_range _ _).1,hg,site_bound ht
    (conv_stochastic (Q_stochastic hk) (Q_stochastic hk)) (profile_sym X t) hg⟩

end LinearCycles.Tests
end
