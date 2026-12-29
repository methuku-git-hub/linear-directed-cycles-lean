module

public import LinearCycles.ResidualMean

/-! Use the original loads before any watch sets are subtracted for the contact constraints on pairs of turns. -/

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

def unfiltered (q : Turn V) (v : V) (x : Draw X A) :=
  load Z W T (fun z => F z v) x q / d

variable {F d Z T W}
omit [Fintype V] [Fintype A] in
theorem full_dep (q : Turn V) (v : V) :
    Depends (Ω := Outcome X A) (coordinates q) (unfiltered Z W T F d q v) := by
  intro x y h
  simp only [unfiltered,load,record_local Z W T q h]

omit [Fintype V] [Fintype A] in
theorem full_nn (hd : 0 < d) (hn : ∀ z v, 0 ≤ F z v) (q : Turn V) (v : V) (x : Draw X A) :
    0 ≤ unfiltered Z W T F d q v x :=
  div_nonneg (load_nn (fun z => hn z v)) hd.le

theorem full_site (Z : Finset V) (W : Kernel V) (T : Triple V) (F : A → V → ℝ) (d : ℝ) (v : V) :
    ∑ q, (independent (sample P a)).mean (unfiltered Z W T F d q v) =
      (∑ q, cost P a Z W T q (fun z => F z v))/d := by
  unfold unfiltered
  simp only [div_eq_mul_inv,Law.scale_right,Finset.sum_mul]
  rfl

variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
include h
theorem full_total (W : Kernel V) (hd : 1 ≤ p*m) (hL : 0 ≤ L)
    (hn : ∀ z v, 0 ≤ F z v) (hf : ∀ z, ∑ v, F z v ≤ L) (b : Arc V) :
    ∑ v, through ends (fun q =>
      (independent (sample P a₀)).mean (unfiltered Z W T F (p*m) q v)) b ≤
        activity p (joint T Z o) b * (20*L) := by
  have he (q : Turn V) (v : V) : unfiltered Z W T F (p*m) q v =
      thin (X := X) Z W T F (p*m) (fun _ _ => ∅) q v := by
    funext x; simp [unfiltered,thin]
  simp_rw [he]
  exact thin_total P (fun _ _ => ∅) h a₀ W hd hL hn hf b

end LinearCycles.Sampling
end
