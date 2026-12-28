module

public import LinearCycles.ScalePower

/-! An explicit cycle bound at the walk scale and a uniform reduction to arbitrarily large scales. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real Filter
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u r : ℕ}

variable {γ ξ : ℝ} {R : ℕ} {K : Kernel V}

def WalkScale (X : Digraph V) (e : V) (R : ℕ) (K : Kernel V) (γ ξ : ℝ) :=
  Diffuse X e (R^4) K (exp ((R:ℝ)^γ)) ((R:ℝ)^7) ξ

theorem WalkScale.order (h : WalkScale X e R K γ ξ) :
    exp ((R:ℝ)^γ) ≤ (Nat.card V : ℝ) := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun b _ => h.max_entry e b
  rw [h.st.row,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hl
  exact hl

theorem walk_scale_cycle (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V)
      (K : Kernel V) (ξ : ℝ), 0 ≤ ξ → ξ ≤ 1/10^64 →
      Connected X → VertexTransitive X → WalkScale X e R K γ ξ →
      ∃ C : Cycle X, (Nat.card V : ℝ) / (200*(R:ℝ)^22) ≤ C.length := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (exp_power hγ 100 78)
  refine ⟨max N (10^130),?_⟩
  intro R hR V _ X e K ξ he hξ hc ht h
  have hd : (10*(↑(R^4 : ℕ):ℝ))^2 * ((R:ℝ)^7)^10 ≤ exp ((R:ℝ)^γ) := by
    push_cast
    convert hN R ((le_max_left _ _).trans hR) using 1
    ring
  have hr : (10:ℝ)^130 ≤ R := by exact_mod_cast (show 10^130 ≤ R from (le_max_right _ _).trans hR)
  have hl : (10:ℝ)^130 ≤ (R:ℝ)^7 := hr.trans (le_self_pow₀ (by linarith) (by decide))
  obtain ⟨C,hC⟩ := Diffuse.cycle h hc ht he hξ hl hd
  refine ⟨C,le_trans (le_of_eq ?_) hC⟩
  unfold Tests.density
  push_cast
  ring

/-- Simultaneously force a large fixed forward ball and exclude all bounded
walk scales. The threshold M can depend on u and the other fixed constants. -/
theorem unbounded_scales (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ u ≥ N, ∀ M : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (∃ C : Cycle X, δ * (Nat.card V : ℝ) ≤ C.length) ∨
        (exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) ∧
        ∀ (R : ℕ) (K : Kernel V) (ξ : ℝ), u^40 ≤ 4*R → 0 ≤ ξ → ξ ≤ 1/10^64 →
          WalkScale X e R K γ ξ → M < R) := by
  obtain ⟨a,ha⟩ := large_forward
  obtain ⟨b,hb⟩ := walk_scale_cycle hγ
  refine ⟨max a (4*b+1),?_⟩
  intro u hu M
  obtain ⟨δ,hδ,h⟩ := ha u ((le_max_left _ _).trans hu)
  have hm : 4*b+1 ≤ u := (le_max_right _ _).trans hu
  have h₀ : u ≤ u^40 := Nat.le_self_pow (by decide) u
  let d := 1 / (200*((M:ℝ)+1)^22)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min δ d,lt_min hδ hd,?_⟩
  intro V _ X e hn hc ht
  apply or_iff_not_imp_left.mpr
  intro none
  refine ⟨(h V X e hn hc ht).resolve_left ?_,?_⟩
  · rintro ⟨C,hC⟩
    exact none ⟨C,(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hC⟩
  intro R K ξ hR he hξ hK
  by_contra! hM
  obtain ⟨C,hC⟩ := hb R (by omega) V X e K ξ he hξ hc ht hK
  apply none
  refine ⟨C,le_trans ?_ hC⟩
  have hr : 0 < R := by omega
  rw [div_eq_mul_one_div,mul_comm (Nat.cast _ : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) ?_)
  have ht' : (R:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (show R ≤ M+1 by omega)
  gcongr

end LinearCycles
end
