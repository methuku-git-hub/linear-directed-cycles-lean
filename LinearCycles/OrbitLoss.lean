module

public import LinearCycles.OrbitPaths

/-! The omitted mass at unit weight per start equals the order times the discarded probability. A full stationary law loses nothing. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Pieces Tests
namespace Paths
variable {w : A → ℝ} {F G : A → V} (st : Stochastic X K) (hw : ∀ z, 0 ≤ w z)
    (h : ∀ u v, translates X w F G u v ≤ K u v)

theorem orbit_loss : (orbit st hw h).loss = Fintype.card V * (1 - ∑ z, w z) := by
  have hh := orbit_bill st hw h (fun _ => 1)
  simp only [bill,measure,mul_one,Law.mean_const] at hh
  rw [loss_eq,mul_sub,mul_one]
  exact congrArg ((Fintype.card V:ℝ) - ·) hh

theorem translates_full (X : Digraph V) (μ : Law A) (F G : A → V) (u v : V) :
    translates X μ.mass F G u v = stationary X μ F G u v := by
  unfold translates stationary Law.prob Law.mean
  refine congrArg ((Fintype.card V:ℝ) * ·) (sum_congr rfl fun g _ =>
    congrArg ((flat (Aut X)).mass g * ·) (sum_congr rfl fun z _ => ?_))
  by_cases h : g • F z = u ∧ g • G z = v <;> simp [h]

def allRecords (ht : VertexTransitive X) (μ : Law A) (F G : A → V) :
    Paths X (stationary X μ F G) (Aut X × A) :=
  orbit (stationary_st ht μ F G) μ.nonneg (fun u v => (translates_full X μ F G u v).le)

theorem allRecords_loss (ht : VertexTransitive X) (μ : Law A) (F G : A → V) :
    (allRecords ht μ F G).loss = 0 := by
  rw [allRecords,orbit_loss,μ.norm,sub_self,mul_zero]

theorem allRecords_bill (ht : VertexTransitive X) (μ : Law A) (F G : A → V) (f : Aut X × A → ℝ) :
    (allRecords ht μ F G).bill f = Fintype.card V * (translated X μ).mean f := by
  rw [allRecords,orbit_bill,translate_mean]
  rfl

end Paths

end LinearCycles.Sampling
end
