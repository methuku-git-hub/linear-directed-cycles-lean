module

public import LinearCycles.CenterTests

/-! Existence of a single sparse center set with all five prescribed tests. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L R : Kernel V}

open Prune Law

def Excluded (K : Kernel V) (D : ℝ) (R : Digraph V) (a v j : V) : Prop :=
  R a j ∨ K a v * two K v j > 4 * D⁻¹ * Q K a j

structure Centers (K : Kernel V) (D τ B : ℝ) (T : Triple V) (R : Digraph V)
    (X : Digraph V) (Z : Finset V) : Prop where
  triples : ∀ a b, |B * ∑ v ∈ Z, T a v b - outer T a b| ≤ τ^2 * outer T a b
  rowA : ∀ a, Accurate Z B (τ^2) (two K a)
  rowQ : ∀ a, Accurate Z B (τ^2) (two (Q K) a)
  variation : ∀ a b, X a b → Accurate Z B (τ^2) (fun v => |two K a v - two K b v|)
  excluded : ∀ a v, K a v ≠ 0 →
    Accurate Z B (τ^2) (fun j => if Excluded K D R a v j then two K v j else 0)

/-- The numerical condition is expressed directly in terms of the exponential
tail and two ball sizes. There is no factor equal to the order of the graph. -/
theorem sample_centers {r : ℕ} {D τ B ρ : ℝ} {T : Triple V} {R' : Digraph V}
    (ht : VertexTransitive X) (hk : Stochastic X K) (e : V)
    (hr : 1 ≤ r) (hg : Span X r K) (hτ : 0 < τ) (hb : 1 ≤ B) (hp : 0 < ρ)
    (h : Pruned X (Q K) τ T R') (hm : ∀ a b, K a b ≤ ρ)
    (htm : ∀ a v b, T a v b ≤ ρ * outer T a b)
    (h₁ : sampleTail B ρ (τ^2) ≤ 1/48)
    (h₂ : 5 * ((around X (12*r) e).card : ℝ) * (around X (6*r) e).card *
      sampleTail B ρ (τ^2) ≤ 1/4) :
    ∃ Z : Finset V, Centers K D τ B T R' X Z := by
  let A := two K
  let F := Excluded K D R'
  let f : Fin 5 → V → V → V → ℝ := ![relative T,rowTest A,rowTest (two (Q K)),
    diffTest X A,exclTest K A F]
  have ha : Stochastic X A := conv_stochastic hk hk
  have hma : ∀ a b, A a b ≤ ρ := conv_max hk hm
  have hq := Q_stochastic hk
  have hq₂ : Stochastic X (two (Q K)) := conv_stochastic hq hq
  have hmq : ∀ a b, two (Q K) a b ≤ ρ := conv_max hq (Q_max hk hm)
  have hg' : Span X (2*r) A := hg.two
  have hf (i : Fin 5) : LocalTest X (6*r) ρ (f i) := by
    fin_cases i
    · exact local_relative h hg.Q (by omega) hp.le htm
    · exact local_row ha hg' (by omega) hp.le hma
    · exact local_row hq₂ hg.Q.two (by omega) hp.le hmq
    · exact local_diff ha hg' (by omega) hp.le hma
    · exact local_excl (F := F) ha hg hg' (by omega) hma
  obtain ⟨Z,hZ⟩ := local_sample ht e (6*r) f (fun i => (hf i).1)
    (fun i => (hf i).2.1) (fun i => (hf i).2.2.1)
    hb hp (fun i => (hf i).2.2.2) (sq_pos_of_pos hτ) h₁
    (by rw [show 2*(6*r)=12*r by omega]; norm_num; exact h₂)
  refine ⟨Z,fun a b => relative_accuracy h (hZ 0 a b),?_,?_,?_,?_⟩
  · intro a
    have h' : Accurate Z B (τ^2) (rowTest A a a) := hZ 1 a a
    simpa [Accurate,rowTest,A] using h'
  · intro a
    have h' : Accurate Z B (τ^2) (rowTest (two (Q K)) a a) := hZ 2 a a
    simpa [Accurate,rowTest] using h'
  · intro a b he
    have h' : Accurate Z B (τ^2) (diffTest X A a b) := hZ 3 a b
    simpa [Accurate,diffTest,A,he] using h'
  intro a v he
  have h' : Accurate Z B (τ^2) (exclTest K A F a v) := hZ 4 a v
  simpa [Accurate,exclTest,A,F,he] using h'

end LinearCycles.Kernel
end
