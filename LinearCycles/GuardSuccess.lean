module

public import LinearCycles.GuardActual
public import LinearCycles.SecondStage

/-! A successful disclosure controls unrestricted tests, visits, visits at bulk ends and the end loss test. The last only uses the weights through bulk ends before each step. -/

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
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}
namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Ready F₀ W)

structure Success (s : Stage E p J n F₀ D₂) (h : Ready F₀ W) (x : ∀ i, Ω i) : Prop where
  plain : s.passed h x
  through (v : V) : s.passed (h.restrict (visits F v)) x
  ends (v : V) : s.passed (h.restrict (fun o => v ∈ F.endBulk N D₂ o)) x
  deletion (A : Finset (Place p × V)) : ¬s.badEnd h (F.endBulk N D₂) A x

def retain (E : Experiment P V ρ δ N) (F : Sites.Family T (Place p) V)
    (D₂ : ℕ) (x : ∀ i, Ω i) (o : T) := E.survival (F.endBulk N D₂ o) x

omit [DecidableEq ι] in
theorem retain_nn (E : Experiment P V ρ δ N) (F : Sites.Family T (Place p) V)
    (D₂ : ℕ) (x : ∀ i, Ω i) (o : T) : 0 ≤ retain E F D₂ x o :=
  (E.survival_unit _ _).1

omit [DecidableEq ι] in
theorem retain_le (E : Experiment P V ρ δ N) (F : Sites.Family T (Place p) V)
    (D₂ : ℕ) (x : ∀ i, Ω i) (o : T) : retain E F D₂ x o ≤ 1 :=
  (E.survival_unit _ _).2

def after (s : Stage E p J n F₀ D₂) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (x : ∀ i, Ω i) := s.deliver W x (retain_nn E F D₂ x)

theorem paid (hd : δ ≤ 1/10) (hl : 1 ≤ D₂) (hp : F.Prepared (p.radius+3) D₂ N)
    (hx : s.Success h x)
    (hm : SiteBound F₀ D₂ W (fun v o => v ∈ F.endBulk N D₂ o) (cutoff N (3*D₂))) :
    ∑ o, (1-retain E F D₂ x o) * (W o).adjusted E univ x ∅ ≤ endError p.radius N D₂ ρ :=
  s.end_loss h hd hp.end_card (s.guard_ends h hl hx.ends hm) hx.deletion

theorem mass_lower (hd : δ ≤ 1/10) (hl : 1 ≤ D₂) (hp : F.Prepared (p.radius+3) D₂ N)
    (hx : s.Success h x)
    (hm : SiteBound F₀ D₂ W (fun v o => v ∈ F.endBulk N D₂ o) (cutoff N (3*D₂))) :
    scaled F₀ W ∅ - cutoff N (3*D₂) - endError p.radius N D₂ ρ ≤ scaled F₀ (s.after W x) ∅ := by
  unfold after
  linarith only [s.loss_identity h hx.plain (retain_nn E F D₂ x),s.paid h hd hl hp hx hm]

theorem mass_upper (hx : s.Success h x) (A : Finset (Place p × V)) :
    scaled F₀ (s.after W x) A ≤ scaled F₀ W A + cutoff N (3*D₂) :=
  (s.delivery_le W x (retain_nn _ _ _ _) (retain_le _ _ _ _) A).trans
    (s.upper h hx.plain le_rfl A)

theorem visits_upper (hx : s.Success h x) (v : V) (A : Finset (Place p × V)) :
    scaled F₀ (Guards.restrict (s.after W x) (visits F v)) A ≤
      scaled F₀ (Guards.restrict W (visits F v)) A + cutoff N (3*D₂) := by
  unfold after
  rw [← s.deliver_restrict]
  exact (s.delivery_le _ x (retain_nn _ _ _ _) (retain_le _ _ _ _) A).trans
    (s.upper _ (hx.through v) le_rfl A)

end Stage

end LinearCycles.Guards
end
