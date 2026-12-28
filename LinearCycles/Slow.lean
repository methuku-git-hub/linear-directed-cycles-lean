module

public import LinearCycles.Overlap

/-! Two growth estimates on a finite interval. The slow-step condition is
kept explicit. No diagonal selection or asymptotic estimates are needed. -/

@[expose] public section
open DirectedCycles Real
namespace LinearCycles

/-- Logarithmic size of a closed ball. -/
noncomputable def growth {V : Type} (X : Digraph V) (e : V) (r : ℕ) :=
  log (Nat.card (relationBall X e r))

variable {V : Type} [Fintype V] {X : Digraph V} {e : V}

theorem growth_mono (X : Digraph V) (e : V) : Monotone (growth X e) := by
  intro r t h
  apply log_le_log
  · exact_mod_cast (relationBall_card_bounds X e r).1
  exact_mod_cast ball_mono X e h

theorem growth_nonneg (X : Digraph V) (e : V) (r : ℕ) : 0 ≤ growth X e r :=
  log_nonneg (by exact_mod_cast (relationBall_card_bounds X e r).1)

theorem growth_subadd (ht : VertexTransitive X) (e : V) (a b : ℕ) :
    growth X e (a+b) ≤ growth X e a + growth X e b := by
  have hp : ∀ i, 0 < (Nat.card (relationBall X e i) : ℝ) := fun i => by
    exact_mod_cast (relationBall_card_bounds X e i).1
  unfold growth
  rw [← log_mul (hp a).ne' (hp b).ne']
  apply log_le_log (hp _)
  exact_mod_cast ball_submul X e (automorphismGroup_invariant X)
    (automorphismGroup_transitive X ht) a b

theorem growth_degree (ht : VertexTransitive X) (e : V) (r : ℕ) :
    growth (undirected X) e r ≤ (r : ℝ) * (log 2 + growth X e 1) := by
  classical
  have h1 : growth (undirected X) e 1 ≤ log 2 + growth X e 1 := by
    have hsub : ball (undirected X) 1 e ⊆ ball X 1 e ∪
        Finset.univ.filter (fun y => e ∈ ball X 1 y) := by
      intro y hy
      simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,mem_ball] at hy ⊢
      obtain ⟨z,hz,ha⟩ := hy
      have he : z = e := hz
      subst z
      rcases ha with h | h | h
      · exact Or.inl ⟨e,rfl,Or.inl h⟩
      · exact Or.inl ⟨e,rfl,Or.inr h⟩
      · exact Or.inr ⟨y,rfl,Or.inr h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [ball_cols ht 1 e e, ← two_mul,card_ball,card_ball] at hc
    have hp : 0 < (Nat.card (relationBall X e 1) : ℝ) := by
      exact_mod_cast (relationBall_card_bounds X e 1).1
    unfold growth
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
    apply log_le_log
    · exact_mod_cast (relationBall_card_bounds (undirected X) e 1).1
    exact_mod_cast hc
  have hut : VertexTransitive (undirected X) := by
    intro x y
    obtain ⟨g,hg⟩ := ht x y
    exact ⟨⟨g.toEquiv,fun u v => or_congr (g.map_arc u v) (g.map_arc v u)⟩,hg⟩
  induction r with
  | zero => simp [growth,relationBall]
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (growth_subadd hut e r 1).trans (add_le_add ih h1)

theorem growth_overlap (ht : VertexTransitive X) (s t : ℕ) (e : V) (hs : 1 ≤ s)
    (ht0 : t ≠ 0) (hg : 4 * (s : ℝ) * growth X e t ≤ t) :
    growth (undirected X) e s ≤ log 2 + growth X e t := by
  have hp : 0 < (Nat.card (relationBall X e t) : ℝ) := by
    exact_mod_cast (relationBall_card_bounds X e t).1
  unfold growth
  rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  apply log_le_log
  · exact_mod_cast (relationBall_card_bounds (undirected X) e s).1
  exact_mod_cast ball_overlap ht s t e hs ht0 hg

/-- Propagate a logarithmic bound backwards from the top half of an
interval. A non-slow step propagates it from r+1, a slow one from 2r. -/
theorem propagate (A : ℕ → ℝ) (a η : ℝ) (lo hi : ℕ)
    (hlo : 10^10 ≤ lo) (ha : 0 ≤ a) (hu : a ≤ 100) (hη : η ≤ 1/10^8)
    (top : ∀ r, hi ≤ r → r ≤ 2*hi → A r ≤ a*log r + r*η)
    (slow : ∀ r, lo ≤ r → r < hi → A (r+1) - A r ≤ 1/10^6 →
      2*A r - A (2*r) ≤ a*(log r - log 2)) :
    ∀ r, lo ≤ r → r ≤ 2*hi → A r ≤ a*log r + r*η := by
  have aux : ∀ n r : ℕ, hi ≤ r+n → lo ≤ r → r ≤ 2*hi → A r ≤ a*log r + r*η := by
    intro n
    induction n with
    | zero => exact fun r h _ hr => top r (by omega) hr
    | succ n ih =>
      intro r hn hl hr
      by_cases h : hi ≤ r
      · exact top r h hr
      have hr' : (10:ℝ)^10 ≤ r := by exact_mod_cast hlo.trans hl
      have rp : 0 < (r:ℝ) := by linarith
      by_cases hs : A (r+1) - A r ≤ 1/10^6
      · have h2 := ih (2*r) (by omega) (by omega) (by omega)
        rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) rp.ne'] at h2
        linarith [slow r hl (by omega) hs]
      have h1 := ih (r+1) (by omega) (by omega) (by omega)
      rw [Nat.cast_succ] at h1
      have hd : log (r+1 : ℝ) - log r ≤ 1/10^10 := by
        rw [← log_div (by positivity) rp.ne']
        refine le_trans (log_le_sub_one_of_pos (by positivity)) ?_
        rw [sub_le_iff_le_add,div_le_iff₀ rp]
        linarith
      linarith [mul_le_mul_of_nonneg_left hd ha]
  exact fun r hl hr => aux hi r (by omega) hl hr

end LinearCycles
