module

public import LinearCycles.SeedTraffic
public import LinearCycles.TurnSteps

/-! Each realized record contributes its constituent families with a common event. Summing the weighted events recovers the original turn cost, divided by the chosen scale. -/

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

abbrev Config (V : Type) {A : Type} (R : A → Type) := Turn V × Sigma R

def events (Z : Finset V) (W : Kernel V) (T : Triple V) (R : A → Type) (hd : 0 < d) :
    Events (sample P a) (Config V R) where
  value k x := if record Z W T k.1 x = some k.2.1 then d⁻¹ else 0
  coords k := coordinates k.1
  localize k x y h := by simp only [record_local Z W T k.1 h]
  nonneg k x := by split <;> positivity
  size _ := coordinates_size _

variable (hd : 0 < d)

theorem over_rows (Z : Finset V) (W : Kernel V) (T : Triple V)
    (f : ∀ z, R z → ℝ) (q : Turn V) (x : Draw X A) :
    ∑ l : Sigma R, f l.1 l.2 * (events P a Z W T R hd).value (q,l) x =
      Paths.extend (fun z => ∑ i, f z i) (record Z W T q x) * d⁻¹ := by
  rw [Fintype.sum_sigma]
  cases he : record Z W T q x with
  | none => simp [events,he,Paths.extend]
  | some z =>
    rw [sum_eq_single z]
    · simp [events,he,Paths.extend,Finset.sum_mul]
    · intro y _ hy
      simp [events,he,Ne.symm hy]
    simp

theorem over_turns (Z : Finset V) (W : Kernel V) (T : Triple V) (f : ∀ z, R z → ℝ) :
    (∑ k : Config V R, f k.2.1 k.2.2 * (independent (sample P a)).mean
      ((events P a Z W T R hd).value k)) =
      (∑ q, cost P a Z W T q (fun z => ∑ i, f z i))/d := by
  rw [Fintype.sum_prod_type,Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [← Law.scale]
  rw [← Law.sum]
  simp_rw [over_rows P a hd]
  rw [Law.scale_right,div_eq_mul_inv]
  rfl

variable (h : Frame X r K D τ m T E Z)
    (he : ∀ u j v, P.rejected u j v → T u j v = 0)
include h he in
theorem event_charge (a : Rates p (joint T Z o)) (f : ∀ z, R z → ℝ) (hf : ∀ z i, 0 ≤ f z i)
    (hd : 0 < p*m) :
    (∑ k : Config V R, f k.2.1 k.2.2 * (independent (sample P a)).mean
      ((events P a Z (arcWeight T Z o) T R hd).value k)) ≤
      64*p * P.bill (fun z => ∑ i, f z i) := by
  rw [over_turns P a hd]
  exact sample_charge P h he a (fun z => sum_nonneg fun i _ => hf z i)

end LinearCycles.Sampling
end
