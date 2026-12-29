module

public import LinearCycles.ArcZone
public import LinearCycles.TestScope

/-! For each positive product there is a common site near all the arc tails. After ignoring impossible constraints this gives short range without a support proviso. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Tests Allocation
variable {r n : ℕ} {U : I → Finset (Arc V)}
  {Y : I → V → Draw X A → ℝ} {x : Draw X A} {a₀ r₀ : ℝ}
  (P : ∀ i, Law (Outcome X A i))
  (D E : Rules (Arc V) (Outcome X A))

def spread (X : Digraph V) (r : ℕ) (S : Finset (Arc V)) :=
  ∃ v, ∀ b ∈ S, ReachWithin (undirected X) (15*r) b.1 v

def grouped (X : Digraph V) (r : ℕ) (P : ∀ i, Law (Outcome X A i))
    (D : Rules (Arc V) (Outcome X A)) :=
  ∀ x, (independent P).mass x ≠ 0 → ∀ i, D.fee i x ≠ 0 → spread X r (D.uses i)

omit [Fintype A] in
theorem product_spread {t : Fin (n+1) → I}
    (hf : ∀ i v, Y i v x ≠ 0 → ∀ b ∈ U i, ReachWithin (undirected X) (15*r) b.1 v)
    (ht : productTest U Y n a₀ r₀ t x ≠ 0) : spread X r (footprint U t) := by
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ht)
  have hu : ∀ j, Y (t j) v x ≠ 0 := by
    change ticket U (fun i => Y i v x) univ t ≠ 0 at hv
    unfold ticket at hv
    split at hv
    · exact fun j => prod_ne_zero_iff.mp hv j (mem_univ _)
    contradiction
  refine ⟨v,fun b hb => ?_⟩
  obtain ⟨j,hj⟩ := (at_tuple _ _ _).mp hb
  exact hf _ _ (hu j) b hj

theorem grouped_plus (hd : grouped X r P D) (he : grouped X r P E) :
    grouped X r P (D.plus E) := by
  rintro x hx (i|i)
  · exact hd x hx i
  exact he x hx i

theorem short_discard (h : grouped X r P D) : Short X r (D.discard P).uses := by
  intro i a ha b hb
  change a ∈ if D.possible P i then D.uses i else ∅ at ha
  change b ∈ if D.possible P i then D.uses i else ∅ at hb
  by_cases hi : D.possible P i
  · rw [ite_eq_left hi] at ha hb
    obtain ⟨x,hx,hf⟩ := hi
    obtain ⟨v,hv⟩ := h x hx i hf
    exact ((hv a ha).trans (reverse_underlying (hv b hb))).mono (by omega)
  simp [hi] at ha

end LinearCycles.Sampling
end
