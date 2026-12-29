module

public import LinearCycles.StagedGuards
public import LinearCycles.ErrorBudget

/-! Use the spare probability in the two local lemma applications. At the first draw the conditions may be any collection with a proved common budget for each vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
variable (hc : Connected X) (hg : γ₀ ≤ 1) (htau : τ ≤ 1/10^40) (hξ : 3*ξ ≤ τ^4)
    (h₁ : OfferSetup s.size D₂)
open Region

include G in
theorem double_ball (v : V) :
    ((around X (100*(2*s.size^4)) v).card:ℝ) ≤ exp (height s.size) := by
  have hv : ((around X (100*s.size^4) v).card:ℝ) ≤ exp ((s.size:ℝ)^7) :=
    G.diffuse.ball_size ht v _ le_rfl
  rw [around,card_ball,← log_le_iff_le_exp
    (Nat.cast_pos.mpr (relationBall_card_bounds (undirected X) v _).1)] at hv ⊢
  rw [show 100*(2*s.size^4) = 100*s.size^4 + 100*s.size^4 by omega]
  refine (growth_subadd (underlying_vt ht) v _ _).trans ?_
  unfold height growth
  linarith only [hv,power_pay (k := 7) (l := 15) G.scales.large (by decide),
    show 0 ≤ (s.size:ℝ)^7 by positivity]

include G in
theorem test_volume (v : V) : ((s.nearSites v).card:ℝ) ≤ exp ((s.size:ℝ)^10) :=
  (G.site_volume _).trans (exp_le_exp.mpr (pow_le_pow_right₀ G.scales.one (by decide)))

include hc hg htau hξ h₁ in
theorem first_choice_extra {m : ℕ} (hm : m ≤ 100) (P : V → Draw X s.turn.Ω → Prop)
    (hp : ∀ v, Reliable G.law (s.nearCoords v) (Guards.allowance s.size m) (P v))
    {Z : Draw X s.turn.Ω → Prop} (hZ : CanImpose G.law Z) :
    ∃ l : G.Staged hs, (∀ v, P v l.x) ∧ Z l.x := by
  have hb : 8*height s.size ≤ Guards.allowance s.size m := by
    refine le_trans ?_ (budget_left G.scales.large hm)
    unfold height
    linarith only [power_pay (k := 15) (l := 19) G.scales.large (by decide),
      show 0 ≤ (s.size:ℝ)^15 by positivity]
  let F := atPoints (fun v x => ¬P v x)
  have hf : F.Bounds G.law X (s.size^4) location (6*height s.size) (8*height s.size) :=
    point_bounds _ _ (by unfold height; positivity) G.volume_estimate
      (fun v x y hx hy he => not_congr ((hp v).reads x y hx hy he))
      (fun v => (hp v).risk.trans (exp_le_exp.mpr (neg_le_neg hb)))
  obtain ⟨x,R₀,hd,hp',hz⟩ := G.choose_with_extra hs hc hg htau hξ F hf hZ
  obtain ⟨w⟩ := sample_wiring (G.sampled _ hd)
  obtain ⟨y,hy,_,f⟩ := G.second_with hs.ready hs.stamps hs.products w h₁.partners hd
    h₁.orders h₁.witnesses hc hξ hs.lists (noTests V _) (noTests_bounds _)
  have hn : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨⟨e⟩,inferInstance⟩
  have hh := tour_order_bound (G.weighted hc hξ hs.lists) hn G.frame.small
    (zero_lt_one.trans_le G.scales.center) G.scales.positive (by
      rw [G.scales.degree]
      exact le_trans (by norm_num) h₁.partners.large)
  exact ⟨⟨h₁,by linarith only [hh],x,R₀,hd,w,y,hy,f.some⟩,(fun v => not_not.mp (hp' v)),hz⟩

include hc hg htau hξ h₁ in
theorem first_choice {m : ℕ} (hm : m ≤ 100) (P : V → Draw X s.turn.Ω → Prop)
    (hp : ∀ v, Reliable G.law (s.nearCoords v) (Guards.allowance s.size m) (P v)) :
    ∃ l : G.Staged hs, ∀ v, P v l.x := by
  obtain ⟨l,hp',_⟩ := G.first_choice_extra hs hc hg htau hξ h₁ hm P hp (trivial_extra _)
  exact ⟨l,hp'⟩


end Network
end Selection

end LinearCycles.Pieces
end
