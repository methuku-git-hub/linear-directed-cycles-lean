module

public import LinearCycles.FirstCut

/-! Initialize all erasure and principal invariants at the original rates. Solving the resulting state solves the original problem. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}
variable {T : I → V → ℝ} {N K B₁ d D₂ : ℕ} {p y c₀ M₁ : ℝ} {τ : I → ℝ}
  {Z : V × V → ℕ → ℝ} {H : Finset (I × I)} {f : ∀ i, Ω i}
  {s' : State I V Ω} {J : Finset I}
variable {J₀ : ℕ} {u w α β : ℝ} {A : ℝ}
open Filter

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem board_zero (S : Scheme V) (N : ℕ) (p c₀ M₁ : ℝ) :
    S.board N p c₀ M₁ 0 (fun _ _ => 0) = FirstBoard c₀ := by
  simp [board,FirstBoard,phase,elapsed]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem lift_reweight (hw : ∀ q, 0 ≤ W q) (he : ∀ q, W q ≤ s.item q)
    (h : D.solution (reweight s W hw he)) : D.solution s := by
  obtain ⟨f,hf,hh⟩ := h
  refine ⟨f,fun i hi => ?_,hh⟩
  obtain ⟨hp,hc⟩ := eligible_pos.mp (hf i hi)
  exact eligible_pos.mpr ⟨hp.trans_le (he ⟨i,f i⟩),hc⟩

theorem Fixed.opening (hf : Fixed B Γ Y ρ₀) (hu : L.Adequate S D)
    (ht : ∀ i, L.total S D B Γ Y ρ₀ s.item i ≤ 1/1000) :
    ∃ t : State I V Ω, t.past = s.past ∧ (D.solution t → D.solution s) ∧
      L.Enforced S D B Γ Y t.item ∧ ∀ i, L.total S D B Γ Y ρ₀ t.item i ≤ 1/1000 := by
  obtain ⟨w,hw,he,hh,hl⟩ := hf.enforce (W := s.item) (fun _ => s.nonneg _ _) hu
  exact ⟨reweight s w hw he,rfl,lift_reweight hw he,hh,fun i => (hl i).trans (ht i)⟩

theorem Start.initialize [Fintype V] (hs : L.Start S D s N K J₀ D₂ c₀ α)
    (hα : 0 < α) (ht : D.Pins T N) (hn : EndScale N d)
    (hb : 5*K + (4*B₁+1) ≤ 50*(d+1))
    (hw : ∀ i v, ¬ D.strong i v → trialRate N d ≤ T i v)
    (hu : L.Adequate S D)
    (hc : S.Controlled N (trialRate N B₁) c₀ M₁)
    (hp : ∀ i v, v ∈ D.ends i → L.cap i v ≤ T i v) :
    let p := trialRate N B₁
    let Γ := D.premium T (p^4) (steepness N d) (priceScale N K) (fun _ => 0)
    let Y := Signals (I := I) (signalSlope N d) (fun _ => 0)
    let B := S.board N p c₀ M₁ 0 (fun _ _ => 0)
    ∃ t : State I V Ω, t.past = s.past ∧ (D.solution t → D.solution s) ∧
      D.Principal T S.metric N p (c₀*S.multiplier) S.fog 0 t ∧ L.Enforced S D B Γ Y t.item ∧
      ∀ i, L.total S D B Γ Y (firstSlope D₂ α) t.item i ≤ 1/1000 := by
  intro p Γ Y B
  have hf : Fixed B Γ Y (firstSlope D₂ α) := by
    refine ⟨?_,fun i => (ht.premium_range _ _ (by unfold priceScale; positivity) _ i).1,
      fun _ => (exp_pos _).le,(firstSlope_pos hα _).le⟩
    rw [show B = FirstBoard c₀ from board_zero _ _ _ _ _]
    exact hs.first_board
  have he : ∀ i, L.total S D B Γ Y (firstSlope D₂ α) s.item i ≤ 1/1000 := by
    rw [show B = FirstBoard c₀ from board_zero _ _ _ _ _]
    exact hs.first_cost (initial_premium ht hn hb) ht hn.charge.cap hw
  obtain ⟨t,ht',hl,ha,hcost⟩ := hf.opening hu he
  refine ⟨t,ht',hl,ha.principal hc ?_ hs.size ?_ hf hp ?_,ha,hcost⟩
  · rw [phase,pow_zero]
    linarith only [hc.1.clock.threshold.2]
  · exact fun i _ => (hcost i).trans (by norm_num)
  intro i v hv
  have h₁ := hs.high
  have h₂ := hs.deep
  have h₃ := hs.wide
  rw [hs.bulk i v hv,smallLoad,rpow_neg hs.pos.le,
    show (12:ℝ) = ↑(12:ℕ) by norm_num,rpow_natCast,← one_div]
  exact rate_anti hs.one (show 12 ≤ D₂/2 by omega)

end Limits

end LinearCycles.ListChoice
end
