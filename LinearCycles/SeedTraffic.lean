module

public import LinearCycles.SeedCost

/-! The normalized expected charge of successful sampled turns is bounded by 64 times the sampling rate times the original walk charge. Each term uses only the two arcs and its own seed. -/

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

def coordinates (q : Turn V) : Finset (Coordinate V) := {.inl q.1,.inl q.2,.inr q}

omit [Fintype V] in
theorem coordinates_size (q : Turn V) : (coordinates q).card ≤ 6 := by
  unfold coordinates
  exact le_trans (card_insert_le _ _) (by
    have := card_insert_le (α := Coordinate V) (.inl q.2) {.inr q}
    simp only [card_singleton] at this
    omega)

omit [Fintype V] [Fintype A] in
theorem record_local (Z : Finset V) (W : Kernel V) (T : Triple V) (q : Turn V)
    {x y : Draw X A} (h : Agree (coordinates q) x y) :
    record Z W T q x = record Z W T q y := by
  simp only [record,choices,seeds,h (.inl q.1) (by simp [coordinates]),
    h (.inl q.2) (by simp [coordinates]),h (.inr q) (by simp [coordinates])]

theorem seed_support (x : Draw X A) (hx : (independent (sample P a)).mass x ≠ 0)
    (q : Turn V) (u v : V) :
    (P.bridge u v).mass (seeds x q (u,v)) ≠ 0 := by
  have hn : (seedLaw P).mass (seeds x q) ≠ 0 :=
    fun h => hx (prod_eq_zero (mem_univ (Sum.inr q : Coordinate V)) (show (sample P a (.inr q)).mass (x (.inr q)) = 0 from h))
  exact fun h => hn (prod_eq_zero (mem_univ (u,v)) h)

variable (h : Frame X r K D τ m T E Z) (he : ∀ u j v, P.rejected u j v → T u j v = 0)
include h he

theorem record_support (x : Draw X A) (hx : (independent (sample P a)).mass x ≠ 0)
    {q : Turn V} {z : A} (hz : record Z W T q x = some z) :
    Legal Z W q ∧
    0 < P.value (endpoint q.1 (choices x q.1)) (endpoint q.2 (choices x q.2)) z := by
  unfold record pick at hz
  split at hz
  next hl =>
    refine ⟨hl,?_⟩
    split at hz <;> [skip; contradiction]
    split at hz <;> [skip; contradiction]
    split at hz <;> [contradiction; skip]
    next ht =>
      obtain ⟨b,hb,hp⟩ := reaches P h he ht (seed_support P a x hx q _ _)
      rw [hz] at hb
      rwa [Option.some.inj hb]
  contradiction

theorem sample_charge (a : Rates p (joint T Z o)) (hf : ∀ z, 0 ≤ f z) :
    (∑ q, cost P a Z (arcWeight T Z o) T q f)/(p*m) ≤ 64*p * P.bill f := by
  refine divided_tally P h he hf a.rate (o := o) (fun _ hn => cost_off _ _ hn _ _) (fun q => ?_)
  by_cases hl : Legal Z (arcWeight T Z o) q
  · exact (cost_on _ _ hl _ _).le
  rw [cost_off P a hl]
  exact tally_pos (h.marginals o) _ (bridge_nonneg P hf T) q

end LinearCycles.Sampling
end
