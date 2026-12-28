module

public import LinearCycles.VisitBall

/-! A list with a linear bound in metric balls has few neighbors in any other ball. Deduplication of the list is used only to define the event of an encounter. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}

variable {I : Type} {U : Finset I} {z₁ : I → V} {W : Kernel V} {B σ : ℝ}

def LinearVisits (W : Kernel V) (U : Finset I) (z : I → V) (B : ℝ) :=
  ∀ v (t : ℝ), 1 ≤ t → ((U.filter (fun a => z a ∈ near W v t)).card:ℝ) ≤ B*t

def neighborhood (W : Kernel V) (U : Finset I) (z : I → V) (σ : ℝ) :=
  U.biUnion (fun a => near W (z a) σ)

def ShellCount (W : Kernel V) (S : Finset V) (B : ℝ) :=
  ∀ v (t : ℝ), 1 ≤ t → ((S ∩ near W v t).card:ℝ) ≤ B*t

theorem LinearVisits.neighbors (h : LinearVisits W U z₁ B) (hp : 0 ≤ B)
    (hw : Light W) (hs : ∀ x y, best W x y = best W y x)
    (hv : ∀ x (t : ℝ), ((near W x t).card:ℝ) ≤ 2 * exp t)
    (hσ : 0 ≤ σ) :
    ShellCount W (neighborhood W U z₁ σ) (2*B*exp (2*σ)) := by
  intro v t ht
  let A := U.filter (fun a => z₁ a ∈ near W v (t+σ))
  have hu : neighborhood W U z₁ σ ∩ near W v t ⊆ A.biUnion (fun a => near W (z₁ a) σ) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp h₁
    refine mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,he⟩
    have hh := (mem_filter.mp he).2
    rw [hs] at hh
    rw [neg_add,exp_add]
    exact (mul_le_mul (mem_filter.mp h₂).2 hh (exp_pos _).le (hw.positive v x)).trans (hw.triangle _ _ _)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum fun a _ => hv (z₁ a) σ) ?_
  rw [sum_const,nsmul_eq_mul]
  have hh : t+σ ≤ t*exp σ := by
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_left (add_one_le_exp σ) (by linarith : 0 ≤ t))
  have hb : (A.card:ℝ) ≤ B*(t*exp σ) := (h v _ (by linarith : 1 ≤ t+σ)).trans
    (mul_le_mul_of_nonneg_left hh hp)
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 * exp σ)).trans_eq
    (by rw [two_mul σ,exp_add]; ring)

end LinearCycles.Pieces
end
