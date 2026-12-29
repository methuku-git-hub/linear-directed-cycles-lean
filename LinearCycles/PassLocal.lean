module

public import LinearCycles.FailureLocal
public import LinearCycles.FamilyLocale

/-! Obtain all the single-family estimates at once. A restriction to a vertex outside the local set vanishes on every marked version. -/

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
namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Ready F₀ W)
    (hc : Carried W) (hy : Housed F Y) (he : E.withinSites S Y)
variable (hm : (Y.card:ℝ) ≤ exp ((N:ℝ)^10))
include hc hy he hm

theorem pass_test : Reliable P S (Guards.allowance N 1) (s.passed h) := by
  have hp := s.scale.pos
  exact (s.family_local h hc hy he).reliable s.scale.large h.count hm
    (by unfold cutoff; positivity : 0 < cutoff N (3*D₂)) (s.risk h)

theorem pass_at (f : V → T → Prop) (hs : ∀ v o, f v o → visits F v o) :
    Reliable P S (Guards.allowance N 2) (fun x => ∀ v, s.passed (h.restrict (f v)) x) := by
  have hv := hm.trans (exp_le_exp.mpr (pow_le_pow_right₀ s.one (by decide : 10 ≤ 15)))
  refine (Reliable.across Y (fun v _ => s.passed (h.restrict (f v)))
    (fun v _ => s.pass_test _ (hc.restrict _) hy he hm) hv).congr fun x _ => ?_
  refine ⟨fun hx v => ?_,fun hx v _ => hx v⟩
  by_cases hv : v ∈ Y
  · exact hx v hv
  exact fun A => s.restricted_empty h hc hy f hs hv A x

theorem successful (hd : δ ≤ 1/10) (hl : 400 ≤ D₂) (hp : F.Prepared (p.radius+3) D₂ N) :
    Reliable P S (Guards.allowance N 4) (s.Success h) := by
  have hn := s.scale.pos
  have ha := s.pass_test h hc hy he hm
  have hb := s.pass_at h hc hy he hm (visits F) (fun _ _ h => h)
  have hc' := s.pass_at h hc hy he hm (fun v o => v ∈ F.endBulk N D₂ o) (by
    intro v o ho
    obtain ⟨i,hi,_,hi'⟩ := (Sites.Family.mem_endBulk.mp ho).1
    exact ⟨i,hi,hi'⟩)
  have hd' := (s.loss_local h hc hy he).reliable s.scale.large h.count hm
    (by unfold cutoff; positivity : 0 < cutoff N (D₂/10)) (s.end_risk h hd hp.end_card hl)
  have h₁ := Reliable.combine s.one ha hd'
  have h₂ := Reliable.combine s.one hb hc'
  exact (Reliable.combine s.one (h₁.lower (by decide : 2 ≤ 3)) h₂).congr fun _ _ =>
    ⟨fun h => ⟨h.1.1,h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.plain,h.deletion⟩,h.through,h.ends⟩⟩

end Stage

end LinearCycles.Guards
end
