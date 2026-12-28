module

public import LinearCycles.Reduction
public import DirectedCycles.GrowthArithmetic

/-! Comparing fixed forward and undirected balls by counting overlaps. -/

@[expose] public section
open DirectedCycles
open scoped Classical
namespace LinearCycles

variable {V : Type} [Fintype V] {X : Digraph V}

noncomputable def ball (X : Digraph V) (t : ℕ) (x : V) : Finset V :=
  (relationBall X x t).toFinset

@[simp] theorem mem_ball (t : ℕ) (x y : V) :
    y ∈ ball X t x ↔ y ∈ relationBall X x t := Set.mem_toFinset

theorem card_ball (t : ℕ) (x : V) :
    (ball X t x).card = Nat.card (relationBall X x t) := by
  simp only [ball, Set.toFinset_card, Nat.card_eq_fintype_card]

theorem ball_map (g : Automorphism X) (t : ℕ) (x y : V) :
    g.toEquiv y ∈ ball X t (g.toEquiv x) ↔ y ∈ ball X t x := by
  simp only [mem_ball, relationBall_iff_reachWithin]
  constructor
  · intro h
    have fi : ∀ u v, X u v → X (g.toEquiv.symm u) (g.toEquiv.symm v) := by
      intro u v huv
      apply (g.map_arc _ _).mp
      simpa using huv
    simpa using h.map g.toEquiv.symm fi
  · exact fun h => h.map g.toEquiv (fun u v => (g.map_arc u v).mpr)

theorem ball_rows (ht : VertexTransitive X) (t : ℕ) (x y : V) :
    (ball X t x).card = (ball X t y).card := by
  obtain ⟨g,rfl⟩ := ht x y
  exact Finset.card_equiv g.toEquiv (fun z => (ball_map g t x z).symm)

theorem ball_cols (ht : VertexTransitive X) (t : ℕ) (e y : V) :
    (Finset.univ.filter fun x => y ∈ ball X t x).card = (ball X t e).card := by
  let f := fun z => (Finset.univ.filter fun x => z ∈ ball X t x).card
  have hf : ∀ z, f z = f y := by
    intro z
    obtain ⟨g,rfl⟩ := ht z y
    apply Finset.card_equiv g.toEquiv
    intro w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ball_map]
  have h : ∑ z, f z = ∑ x : V, (ball X t x).card := by
    have he := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun x z => z ∈ ball X t x) (s := Finset.univ) (t := Finset.univ)
    have fill : ∀ x, (Finset.univ.filter fun y => y ∈ ball X t x) = ball X t x :=
      fun x => by ext; simp
    simpa only [f,Finset.bipartiteAbove, Finset.bipartiteBelow,fill] using he.symm
  have eq : Fintype.card V * f y = Fintype.card V * (ball X t e).card := by
    calc
      _ = ∑ z : V, f z := by
        rw [Finset.sum_congr rfl (fun z _ => hf z)]
        simp
      _ = _ := h.trans (by
        rw [Finset.sum_congr rfl (fun z _ => ball_rows ht t z e)]
        simp)
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨e⟩) eq

theorem ball_loss (ht : VertexTransitive X) (j : ℕ) (e u v : V)
    (huv : undirected X u v) :
    (ball X j u \ ball X j v).card ≤ (ball X (j+1) e).card - (ball X j e).card := by
  have sub : ∀ a b, X a b → (ball X j a ∪ ball X j b) ⊆ ball X (j+1) a := by
    intro a b hab z hz
    simp only [Finset.mem_union, mem_ball, relationBall_iff_reachWithin] at hz ⊢
    rcases hz with h|h
    · exact h.mono (by omega)
    · rw [add_comm]
      exact (ReachWithin.arc hab).trans h
  have hs : (ball X j u ∪ ball X j v).card ≤ (ball X (j+1) e).card := by
    rcases huv with h|h
    · exact (Finset.card_le_card (sub u v h)).trans_eq (ball_rows ht _ _ _)
    · rw [Finset.union_comm]
      exact (Finset.card_le_card (sub v u h)).trans_eq (ball_rows ht _ _ _)
  have hd := Finset.card_sdiff_add_card_inter (ball X j u) (ball X j v)
  have he := Finset.card_union_add_card_inter (ball X j u) (ball X j v)
  have hv := ball_rows ht j v e
  omega

theorem loss_distance (ht : VertexTransitive X) (j s : ℕ) (e y : V)
    (hy : y ∈ relationBall (undirected X) e s) :
    (ball X j e \ ball X j y).card ≤
      s * ((ball X (j+1) e).card - (ball X j e).card) := by
  induction s generalizing y with
  | zero =>
    have he : y = e := hy
    simp [he]
  | succ s ih =>
    obtain ⟨z,hz,he⟩ := hy
    rw [Nat.succ_mul]
    rcases he with rfl | h
    · exact le_trans (ih _ hz) (Nat.le_add_right _ _)
    have sub : ball X j e \ ball X j y ⊆ (ball X j e \ ball X j z) ∪
        (ball X j z \ ball X j y) := by
      intro u hu
      simp only [Finset.mem_sdiff,Finset.mem_union] at hu ⊢
      tauto
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (ih z hz) (ball_loss ht j e z y h)))

theorem overlap_at_step (ht : VertexTransitive X) (j s : ℕ) (e : V)
    (h : 2*s*((ball X (j+1) e).card - (ball X j e).card) ≤ (ball X j e).card) :
    (ball (undirected X) s e).card ≤ 2 * (ball X j e).card := by
  let U := ball (undirected X) s e
  let B := ball X j e
  have dbl := Finset.card_mul_le_card_mul (fun x z => z ∈ ball X j x)
    (s := U) (t := B) (m := (B.card + 1)/2) (n := B.card)
    (by
      intro x hx
      have hd := loss_distance ht j s e x ((mem_ball _ _ _).mp hx)
      have hi := Finset.card_sdiff_add_card_inter B (ball X j x)
      rw [mul_assoc] at h
      have ha : Finset.bipartiteAbove (fun x z => z ∈ ball X j x) B x =
          B ∩ ball X j x := by ext; simp [Finset.bipartiteAbove]
      rw [ha]
      change 2 * _ ≤ B.card at h
      change (B \ ball X j x).card ≤ _ at hd
      omega)
    (by
      intro y _
      refine le_trans ?_ (ball_cols ht j e y).le
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  have hp : 0 < B.card := by
    dsimp [B]
    rw [card_ball]
    exact (relationBall_card_bounds X e j).1
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    U.card * B.card ≤ U.card * ((B.card+1)/2 * 2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 * B.card * B.card := by rw [← mul_assoc]; nlinarith

/-- No limiting passage is needed for the ball-overlap inequality. -/
theorem ball_overlap (ht : VertexTransitive X) (s t : ℕ) (e : V) (hs : 1 ≤ s) (ht0 : t ≠ 0)
    (hg : 4 * (s : ℝ) * Real.log (Nat.card (relationBall X e t)) ≤ t) :
    Nat.card (relationBall (undirected X) e s) ≤ 2 * Nat.card (relationBall X e t) := by
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have sp : 0 < (s : ℝ) := by linarith
  let f := fun i => (ball X i e).card
  let ρ : ℝ := 1 + 1/(2*s : ℝ)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hd : 0 < (f t : ℝ) := by
    unfold f
    rw [card_ball]
    exact_mod_cast (relationBall_card_bounds X e t).1
  have hb : (f t : ℝ) ≤ ρ^t := by
    apply (Real.log_le_log_iff hd (pow_pos hp _)).mp
    rw [Real.log_pow]
    rw [← card_ball] at hg
    calc Real.log (f t) ≤ (t : ℝ) * (1 / (4 * s)) := by
           rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
           exact hg
         _ ≤ _ := mul_le_mul_of_nonneg_left (log_growth_lower hs') (Nat.cast_nonneg t)
  have step : ∃ j < t, 2*s*(f (j+1)-f j) ≤ f j := by
    by_contra! bad
    have growth : ∀ j < t, ρ * f j < (f (j+1) : ℝ) := by
      intro j hj
      have hb' := bad j hj
      have hm : f j ≤ f (j+1) := Finset.card_le_card fun z hz =>
        (mem_ball _ _ _).mpr (relationBall_step _ _ _ ((mem_ball _ _ _).mp hz))
      have hcast : (f j : ℝ) < 2*s*((f (j+1) : ℝ)-f j) := by
        rw [← Nat.cast_sub hm]
        exact_mod_cast hb'
      unfold ρ
      rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
      linarith
    have hi : ∀ k ≤ t, k ≠ 0 → ρ^k < (f k : ℝ) := by
      intro k hk hne
      induction k with
      | zero => contradiction
      | succ k ih =>
        rw [pow_succ']
        apply lt_of_le_of_lt _ (growth k hk)
        apply mul_le_mul_of_nonneg_left _ hp.le
        by_cases hk0 : k = 0
        · subst k
          rw [pow_zero]
          unfold f
          rw [card_ball]
          exact_mod_cast (relationBall_card_bounds X e 0).1
        exact (ih (by omega) hk0).le
    exact (hi t le_rfl ht0).not_ge hb
  obtain ⟨j,hj,he⟩ := step
  rw [← card_ball]
  refine le_trans (overlap_at_step ht j s e he) ?_
  rw [card_ball]
  exact Nat.mul_le_mul_left _ (ball_mono _ _ hj.le)

end LinearCycles
