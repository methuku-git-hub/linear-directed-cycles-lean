module

public import LinearCycles.VisitGap

/-! A linear bound on the number of slots in a metric ball, with multiplicity. The estimate applies to every subset of the slots of the walk. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Intervals.Model
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n : ℕ} {x y : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b C H L R : ℕ}
variable {K : Kernel V} {M G : ℕ} {β : ℝ} {Y : ℕ → Fin M → V} {a b' : Fin M} {v : V}

theorem SeparatedVisits.window (hs : SeparatedVisits K β G n M Y)
    (hk : Light K) (hsym : ∀ a b, K a b = K b a) (hb : 0 < β) (ht : 1 ≤ t)
    (hi : i ≤ j) (hj : j < n) (h₁ : Y i a ∈ near K v t) (h₂ : Y j b' ∈ near K v t) :
    ((j+1-i:ℕ):ℝ) ≤ ((G:ℝ)+2/β)*t := by
  have ht' : 0 < t := by linarith
  by_cases h : G ≤ j+1-i
  · have ha := (mem_filter.mp h₁).2
    have hh := (mem_filter.mp h₂).2
    rw [best_symm hk hsym v (Y i a)] at ha
    have hu := ((mul_le_mul ha hh (exp_pos _).le (hk.positive _ _)).trans
      (hk.triangle _ _ _)).trans_lt (hs i j hi hj h a b')
    rw [← exp_add,exp_lt_exp] at hu
    rw [add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith
  have hu : ((j+1-i:ℕ):ℝ) ≤ G := by exact_mod_cast le_of_not_ge h
  exact hu.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ 2/β)).trans
    (le_mul_of_one_le_right (by positivity) ht))

theorem SeparatedVisits.count (hs : SeparatedVisits K β G n M Y)
    (hk : Light K) (hsym : ∀ a b, K a b = K b a) (hb : 0 < β) (ht : 1 ≤ t)
    (S : Finset (ℕ × Fin M)) (hv : ∀ z ∈ S, z.1 < n ∧ Y z.1 z.2 ∈ near K v t) :
    (S.card:ℝ) ≤ ((G:ℝ)+2/β)*M*t := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · rw [card_empty,Nat.cast_zero]
    have : 0 ≤ t := by linarith
    positivity
  obtain ⟨a,ha,hl⟩ := exists_min_image S Prod.fst h
  obtain ⟨b,hb',hu⟩ := exists_max_image S Prod.fst h
  have hd := hs.window hk hsym hb ht (hl b hb') (hv b hb').1 (hv a ha).2 (hv b hb').2
  have hc : S ⊆ Icc a.1 b.1 ×ˢ (univ : Finset (Fin M)) := by
    intro z hz
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hl _ hz,hu _ hz⟩,mem_univ _⟩
  have hf := card_le_card hc
  rw [card_product,card_univ,Fintype.card_fin,Nat.card_Icc] at hf
  rw [mul_right_comm _ (M:ℝ) t]
  exact le_trans (by exact_mod_cast hf) (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg M))

theorem Selected.ball_visits (s : Selected ht e p α ε H C u L b w R)
    {z : Fin R → Letters X p} (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0)
    (g : Aut X) (ht' : 1 ≤ t)
    (S : Finset (ℕ × Fin (p.radius+3))) (hv : ∀ a ∈ S, a.1 < R ∧
      recording ht e p g (List.ofFn z) a.1 a.2 ∈ near (walkMetric ht e p w) v t) :
    (S.card:ℝ) ≤ ((p.cutoff:ℝ)+2/p.beta)*((p.radius+3:ℕ):ℝ)*t :=
  (s.terminal_geometry hz g).count (metric_light _ _ _ _ _ _) (edge_symmetric _ _)
    s.plan.bounds.beta ht' S hv

end LinearCycles.Pieces
end
