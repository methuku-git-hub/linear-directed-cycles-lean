module

public import LinearCycles.LiveTotals
public import LinearCycles.GuardSuccess
public import LinearCycles.StrongInitial

/-! The law of the original list controls the support of every marked version. This is preserved by restrictions, either reservation stage and the additional end deletions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {S : Finset ι} {A : Finset (Place p × V)} {v : V}

def Carried (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀) :=
  ∀ o A, 0 < (W o).value A → F.law.mass o ≠ 0

def Housed (F : Sites.Family T (Place p) V) (Y : Finset V) :=
  ∀ v, F.site v ≠ 0 → v ∈ Y

def Experiment.withinSites (E : Experiment P V ρ δ N) (S : Finset ι) (Y : Finset V) :=
  ∀ x, (independent P).mass x ≠ 0 → ∀ i, ∀ v ∈ Y, v ∈ E.reserve i (x i) → i ∈ S

theorem site_nonzero (ho : F.law.mass o ≠ 0) (hv : visits F v o) : F.site v ≠ 0 := by
  have hn (u : T) (_ : u ∈ univ) :
      0 ≤ F.law.mass u * throughSite F.slots (F.visit u) v :=
    mul_nonneg (F.law.nonneg u) (throughSite_unit _ _ _).1
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (single_le_sum hn (mem_univ o))
  rw [show throughSite F.slots (F.visit o) v = 1 from ite_eq_left hv,mul_one]
  exact lt_of_le_of_ne (F.law.nonneg o) ho.symm

theorem Housed.seen (hy : Housed F Y) (ho : F.law.mass o ≠ 0)
    {i : Place p} (hi : i ∈ F.slots) : F.visit o i ∈ Y :=
  hy _ (site_nonzero ho ⟨i,hi,rfl⟩)

theorem initial_carried {w : T → ℝ} (hw : ∀ o, 0 ≤ w o)
    (hp : ∀ o, 0 < w o → F.law.mass o ≠ 0) :
    Carried (beginPrices F Y₀ N hw) := by
  intro o A ha
  simp only [beginPrices,Prices.initial] at ha
  split at ha
  · exact hp o ha
  exact (lt_irrefl _ ha).elim

theorem actual_carried [Fintype V] (F : Sites.Family T (Place p) V) (N D₂ : ℕ) :
    Carried (actualStart F N D₂) :=
  initial_carried _ (fun o ho => (ho.trans_le (F.start_le _ _ o).2).ne')

theorem rooted_carried [Fintype V] {f : T → ℝ} (hf : ∀ o, 0 ≤ f o) :
    Carried (rootedPrices F Y₀ N D₂ hf) :=
  initial_carried _ (fun o ho => ((pos_of_mul_pos_left ho (hf o)).trans_le (F.start_le _ _ o).2).ne')

theorem Carried.restrict (hc : Carried W) (f : T → Prop) : Carried (Guards.restrict W f) := by
  intro o A ha
  simp only [Guards.restrict,Prices.onlyIf] at ha
  split at ha
  · exact hc _ _ ha
  exact (lt_irrefl _ ha).elim

theorem Carried.after (hc : Carried W) (s : Stage E p J n F₀ D₂) (x : ∀ i, Ω i) :
    Carried (s.after W x) := by
  intro o A ha
  apply hc o A
  by_contra! he
  have hz := le_antisymm he ((W o).nonneg _)
  simp [Stage.after,Stage.deliver,Prices.pass,Prices.adjusted,weight,hz] at ha

end LinearCycles.Guards
end
