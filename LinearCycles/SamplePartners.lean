module

public import LinearCycles.RecordCountBound
public import LinearCycles.FrameDegree

/-! A full degree test suffices for the stopped sum. There are at most 360 units of conditional expected weight involving a coordinate, uniformly in the replacement value. -/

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
open Guards
variable {R : A → Type} [∀ z, Fintype (R z)] {d : ℝ}

theorem affected (hd : 0 < d) (Z : Finset V) (W : Kernel V) (T : Triple V)
    (R : A → Type) [∀ z, Fintype (R z)] (x : Draw X A) (i : Coordinate V) :
    (∑ k ∈ univ.filter (fun k => i ∈ (events P a Z W T R hd).coords k),
      (events P a Z W T R hd).value k x) =
    ∑ q ∈ univ.filter (fun q => i ∈ coordinates q), count P a hd Z W T R x q := by
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : i ∈ coordinates q <;> simp [count,events,h]

variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
    (hd : 0 < p*m) (hx : 1 ≤ p*m) {x : Draw X A}
    (hc : ∀ z, Fintype.card (R z) ≤ 18) (hs : sparse Z (p*m) x)
include h hx hc hs

theorem sample_partners (i : Coordinate V) (t : Outcome X A i) (S : Finset (Coordinate V)) :
    (∑ k ∈ univ.filter (fun k => i ∈ (events P a₀ Z W T R hd).coords k),
      (reveal (sample P a₀) S (Function.update x i t)).mean
        ((events P a₀ Z W T R hd).value k)) ≤ 360 := by
  rw [← Law.sum]
  simp_rw [affected P a₀ hd]
  cases i with
  | inl b =>
    let U := reveal (sample P a₀) S (Function.update x (.inl b) t)
    have eq : univ.filter (fun q => Sum.inl b ∈ coordinates q) =
        univ.filter (fun q => b ∈ ends q) := by ext; simp [coordinates,ends_pair]
    rw [eq]
    refine (U.mono (fun y => incident_bound P a₀ hd Z W T R hc y b)).trans ?_
    rw [Law.scale]
    refine (mul_le_mul_of_nonneg_left (forecast P h a₀ hx hs S (.inl b) t b) (by positivity)).trans ?_
    rw [show 18*(p*m)⁻¹*(20*(p*m)) = 360*((p*m)⁻¹*(p*m)) by ring,inv_mul_cancel₀ hd.ne',mul_one]
  | inr q =>
    refine le_trans ?_ (show 18*(p*m)⁻¹ ≤ 360 by
      linarith only [inv_le_one_of_one_le₀ hx])
    rw [← Law.mean_const (reveal (sample P a₀) S (Function.update x (.inr q) t)) (18*(p*m)⁻¹)]
    apply Law.mono
    intro y
    simpa [Finset.sum_filter,coordinates] using count_cap P a₀ hd Z W T R hc y q

theorem arc_partners {N : ℕ} (hn : 200 ≤ N) (order : ℕ → Coordinate V) (n : ℕ) :
    Stage.partners (events P a₀ Z W T R hd) order n N x := by
  intro j _ t
  refine (sample_partners P h a₀ hd hx hc hs (order j) t (past order (j+1))).trans ?_
  have hN : (200:ℝ) ≤ N := by exact_mod_cast hn
  exact le_trans (by norm_num : (360:ℝ) ≤ 200^2) ((pow_le_pow_left₀ (by norm_num) hN 2).trans
    (pow_le_pow_right₀ (by linarith) (by decide)))

end LinearCycles.Sampling
end
