module

public import LinearCycles.ErrorBudget

/-! All stopping decisions can be read inside the same coordinate set as the supported terms. This includes comparisons with every supported next value. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {c₀ : ℝ} {E : Experiment P V ρ δ N} {S : Finset ι}
    {A : Finset (I × V)} {J : ℕ → ι} {x y : ∀ i, Ω i}
namespace Collection
variable (F : Collection E I ν D K c₀ M) {z : ν}
variable [Fintype ν] {F} (h : F.Local S Y)
include h

theorem Local.failure_reads (A : Finset (I × V)) :
    ReadsOn P S (F.failure A J n U b t) := by
  intro x y hx hy he
  unfold failure allowed capped
  refine exists_congr fun j => and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun k => forall_congr' fun _ => and_congr ?_ ?_
    · exact forall_congr' fun m => by rw [h.total (insert m A) J k x y hx hy he]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    simp only [h.change hx hy he A J k a ha]
  rw [h.total A J (j+1) x y hx hy he,h.total A J 0 x y hx hy he]

theorem Local.reliable (hn : 200 ≤ N) (hd : F.domain.card ≤ N^2)
    (hy : (Y.card:ℝ) ≤ exp ((N:ℝ)^10)) (ht : 0 < t)
    (hp : ∀ A, (independent P).prob (F.failure A J n U b t) ≤ exp (-((N:ℝ)^20))) :
    Reliable P S (allowance N 1) (fun x => ∀ A, ¬F.failure A J n U b t x) :=
  ⟨fun x y hx hy he => forall_congr' fun A =>
    not_congr (h.failure_reads A x y hx hy he),h.risk hn hd hy ht hp⟩

end Collection

end LinearCycles.Guards
end
