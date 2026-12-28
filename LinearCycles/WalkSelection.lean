module

public import LinearCycles.WalkTrial

/-! Identify a length of positive mass and the bounds valid there. The
retained law need only exist strictly before that length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}

structure Selected {V : Type} [Fintype V] {X : Digraph V} (ht : VertexTransitive X)
    (e : V) (p : Plan) (α ε : ℝ) (H C u L b : ℕ) (q : Edge X → ℝ) (R : ℕ)
    : Prop extends Trial ht e p α ε H C u L b where
  valid : q ∈ domain (Edge X)
  pos : 0 < R
  mass : stop (chance ht e p C q) (R-1) ≠ 0

theorem Trial.select (h : Trial ht e p α ε H C u L b) (hq : q ∈ domain (Edge X))
    (hy : stop (chance ht e p C q) i ≠ 0) : Selected ht e p α ε H C u L b q (i+1) :=
  ⟨h,hq,by omega,hy⟩

variable (s : Selected ht e p α ε H C u L b q R)
include s

theorem Selected.bound : R ≤ Pieces.limit V := by
  have hh := s.active s.valid (left_ne_zero_of_mul s.mass)
  have := s.pos
  omega

theorem Selected.live :
    shortEnd u < R ∧ ∃ hp : 0 < (model ht e p q).provisional R,
      hazardScale C R/2 < (model ht e p q).debit hp := by
  have he : R-1+1 = R := Nat.sub_add_cancel s.pos
  have hh := (s.ready s.valid).positive (he.trans_le s.bound) s.mass
  rwa [he] at hh

theorem Selected.scale : u^40 ≤ 4*R ∧ 10^5 < R := by
  have hu := s.live.1
  have hh := s.plan.floor
  unfold shortEnd at *
  omega

theorem Selected.advance :
    let D := model ht e p q
    D.Before ε R ∧ 0 < D.provisional R ∧
      ∀ k, 0 < k → k < R → (1-ε)*D.sigma k * D.sigma (R-k) ≤ D.provisional R := by
  have he : R-1+1 = R := Nat.sub_add_cancel s.pos
  have hh := (s.ready s.valid).advance (he.trans_le s.bound) (left_ne_zero_of_mul s.mass)
  rwa [he] at hh

theorem Selected.debit_pos : 0 < (model ht e p q).debit s.advance.2.1 := by
  obtain ⟨hp,he⟩ := s.live.2
  have := s.pos
  exact lt_trans (by unfold hazardScale; positivity) he

theorem Selected.atom (v : V) :
    let D := model ht e p q
    2 * D.observed D.test R v ≤ exp (-(α*R)/100) :=
  prior_atom (framed ht e p q) ht (tag_data ht e q s.plan.bounds) (s.plan.long s.live.1)
    s.advance.1 s.plan.bounds.small s.advance.2.1 s.advance.2.2 v

theorem Selected.degree : growth X e 1 ≤ 6*R := by
  let d := (Nat.card (relationBall X e 1) : ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast (relationBall_card_bounds X e 1).1
  have hb : d ≤ (LinearCycles.ball X p.radius e).card := by
    rw [card_ball,s.plan.radius]
    have hp := s.plan.wide.pos
    unfold d
    exact_mod_cast ball_mono X e (one_le_pow₀ (n := 60) hp)
  have hc : ((LinearCycles.ball X p.radius e).card:ℝ)⁻¹ ≤ 2/d := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le hd hb).trans (by gcongr; norm_num)
  have hr := s.ready s.valid
  have hh := degree_limit hr.action hr.cap hr.nonneg hr.budget.single hr.one hr.tax s.pos
    s.advance.2.1 hr.budget.small s.advance.2.2 hd hc s.debit_pos
  change log d ≤ 6*R
  change log d < log 4 + p.score R + 1 at hh
  have ht : (1:ℝ) ≤ R := by exact_mod_cast s.pos
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),s.plan.bounds.upper R]

end LinearCycles.Pieces
end
