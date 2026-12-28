module

public import LinearCycles.ContinuousPieces

/-! Induction for the causal test, using positivity of shorter normalizers.
The last normalization may vanish, even at a selected length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}

variable (hw : w ∈ domain (Edge X))
include hw

theorem test_cont (hc : Earlier ht e p w n)
    (hp : 0 < (model ht e p w).provisional n) (hx : x.length = n) :
    ContinuousWithinAt (fun q => (model ht e p q).test x) (domain (Edge X)) w := by
  conv => arg 1; ext q; rw [test_eq,hx]
  refine (early_continuous ht e p x w hw).mul ?_
  exact (screen_continuous (p.score n) (p.score n+1)).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_const.mul (observation_continuous hw hc hp (endpoint ht e x)))

theorem earlier_cont (hb : (model ht e p w).Before ε n) : Earlier ht e p w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hn
    let D := model ht e p w
    have hc := ih x.length hn (fun j hj => hb j (hj.trans hn))
    have hu : D.sigma x.length ≤ D.provisional x.length :=
      avg_mono D.law fun y hy => D.pre_upper (hx.trans_eq hy.symm)
    exact test_cont hw hc ((hb _ hn).1.trans_le hu) rfl

theorem next_cont (hc : Earlier ht e p w n)
    (hp : 0 < (model ht e p w).provisional n) : Earlier ht e p w (n+1) := by
  intro y hy hy'
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hy') with he|he
  · exact hc _ hy he
  exact test_cont hw hc hp he

omit hw in
theorem weight_cont (hc : Earlier ht e p w n) (hx : x.length < n) :
    ContinuousWithinAt (fun q => weight (model ht e p q).test x) (domain (Edge X)) w := by
  unfold weight Intervals.mass factors
  apply prod_cont
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := mem_inside.mp hi
  apply hc <;> rw [part_length _ _ h₂] <;> omega

theorem sigma_cont (hc : Earlier ht e p w n) (hi : i < n) :
    ContinuousWithinAt (fun q => (model ht e p q).sigma i) (domain (Edge X)) w :=
  avg_cont hw ht e p (f := fun q => weight (model ht e p q).test)
    (fun _ hx => weight_cont hc (hx.trans_lt hi))

omit hw in
theorem loss_quotient (D : Model (Letters X p) V) (hn : 0 < n) (hp : 0 < D.provisional n) :
    D.debit hp = 1 - D.sigma n / D.provisional n := by
  rw [D.sigma_eq hn hp,mul_div_cancel_right₀ _ hp.ne',sub_sub_cancel]

theorem chance_cont_aux (hc : Earlier ht e p w (i+1))
    (hp : 0 < (model ht e p w).provisional (i+1)) (C : ℕ) :
    ContinuousWithinAt (fun q => chance ht e p C q i) (domain (Edge X)) w := by
  let D := model ht e p
  have hd := provisional_cont hw hc
  have hs := sigma_cont hw (next_cont hw hc hp) (Nat.lt_succ_self (i+1))
  let a := hazardScale C (i+1)
  let F (q) := hazard a (1 - (D q).sigma (i+1) / (D q).provisional (i+1))
  have hf : ContinuousWithinAt F (domain (Edge X)) w :=
    (hazard_continuous a).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.sub (hs.div hd hp.ne'))
  have he (q) (hq : 0 < (D q).provisional (i+1)) : chance ht e p C q i = F q := by
    rw [chance,risk,dite_eq_left hq,loss_quotient _ (by omega)]
  apply hf.congr_of_eventuallyEq _ (he w hp)
  filter_upwards [hd.tendsto.eventually (lt_mem_nhds hp)] with q hq
  exact he q hq

end LinearCycles.Pieces
end
