module

public import LinearCycles.ArcWatch

/-! Reservation sets in the first sample. All seeds have an empty reservation set. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}
variable (Z : Finset V) (W : Kernel V) (T : Triple V) (F : A → V → ℝ) (d : ℝ)
variable (θ : ℝ) {ρ δ : ℝ} {N : ℕ}
open Guards

def arcReserve : ∀ i, Outcome X A i → Finset V
  | .inl b => watch P a Z W T F d θ b
  | .inr _ => fun _ => ∅

variable {Z T F θ}
variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
  (he : ∀ u j v, P.rejected u j v → T u j v = 0)
  (hd : 1 ≤ p*m) (hL : 0 ≤ L) (ht : 0 < θ) (hn : ∀ z v, 0 ≤ F z v)
  (hf : ∀ z, ∑ v, F z v ≤ L) (hN : 20*L ≤ (N:ℝ)*θ)
  (hs : ∀ v, 128*p*P.bill (fun z => F z v) ≤ θ*ρ)
  (hr : ∀ b, 2*p*(∑ v, joint T Z o b v) ≤ δ)
  (hp : 0 ≤ ρ) (hp' : 0 ≤ δ) (hu : δ ≤ 1/2)

def arcExperiment : Experiment (sample P a₀) V ρ δ N where
  reserve := arcReserve P a₀ Z (arcWeight T Z o) T F (p*m) θ
  size i u := by
    cases i with
    | inl b =>
      have hc := (watch_card P (arcWeight T Z o) h a₀ hd hL hn hf b u (θ := θ)).trans hN
      exact_mod_cast (le_of_mul_le_mul_right hc ht)
    | inr _ => exact Nat.zero_le _
  site v := by
    rw [Fintype.sum_sum_type]
    have hz (q : Turn V) : (sample P a₀ (.inr q)).prob (fun u =>
        v ∈ arcReserve P a₀ Z (arcWeight T Z o) T F (p*m) θ (.inr q) u) = 0 := by
      simp [Law.prob,arcReserve]
    simp only [hz,sum_const_zero,add_zero]
    exact le_of_mul_le_mul_left ((watch_site P h a₀ he hn v).trans (hs v)) ht
  rare i := by
    cases i with
    | inl b =>
      exact (watch_rare P a₀ Z (arcWeight T Z o) T F (p*m) θ ht.le b).trans (hr b)
    | inr q => simpa [Law.prob,arcReserve] using hp'
  positive := hp
  small := hu

end LinearCycles.Sampling
end
