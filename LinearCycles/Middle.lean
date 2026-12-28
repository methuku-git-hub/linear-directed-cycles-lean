module

public import LinearCycles.Convolution

/-! Propagating the exceptional mass of the middle-vertex test through any
invariant Markov kernels at its two ends. All estimates hold per start. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L R : Kernel V}
variable {A B : Kernel V} {ρ ξ D : ℝ}

def Majorized (A B : Kernel V) (ρ ξ : ℝ) : Prop :=
  ∃ E : V → V → V → ℝ,
    (∀ a v b, 0 ≤ E a v b) ∧
    (∀ a, ∑ b, ∑ v, E a v b ≤ ξ) ∧
    ∀ a v b, A a v * B v b ≤ ρ * conv A B a b + E a v b

theorem start (h : Stochastic X K) (hD : 0 < D) (he : ∀ a, badMiddle K D a ≤ ξ) :
    Majorized K K D⁻¹ ξ := by
  refine ⟨fun a v b => if K a v * K v b > D⁻¹ * two K a b then K a v*K v b else 0,
    ?_,he,?_⟩
  · intro a v b
    dsimp only
    split
    · exact mul_nonneg (h.nonneg a v) (h.nonneg v b)
    exact le_rfl
  intro a v b
  dsimp only
  split
  · exact le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr hD).le
      ((conv_stochastic h h).nonneg a b))
  next hh => rw [add_zero]; exact le_of_not_gt hh

theorem Majorized.append (h : Majorized A B ρ ξ) (g : Stochastic X R) :
    Majorized A (conv B R) ρ ξ := by
  obtain ⟨E,h₀,he,hm⟩ := h
  refine ⟨fun a v b => ∑ i, E a v i * R i b,
    fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (h₀ _ _ _) (g.nonneg _ _),?_,?_⟩
  · intro a
    rw [sum_comm]
    simp_rw [show ∀ v, ∑ b, ∑ i, E a v i * R i b = ∑ i, E a v i from fun v => by
      rw [sum_comm]
      simp_rw [← Finset.mul_sum,g.row,mul_one]]
    rw [sum_comm]; exact he a
  intro a v b
  rw [← conv_assoc]
  change A a v * ∑ i, B v i * R i b ≤
    ρ * (∑ i, conv A B a i * R i b) + ∑ i, E a v i * R i b
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ =>
    (by simpa only [add_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right (hm a v i) (g.nonneg i b))

theorem Majorized.prepend (h : Majorized A B ρ ξ) (g : Stochastic X L) :
    Majorized (conv L A) B ρ ξ := by
  obtain ⟨E,h₀,he,hm⟩ := h
  refine ⟨fun a v b => ∑ i, L a i * E i v b,
    fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (g.nonneg _ _) (h₀ _ _ _),?_,?_⟩
  · intro a
    simp_rw [show ∀ b, ∑ v, ∑ i, L a i * E i v b = ∑ i, ∑ v, L a i * E i v b from
      fun _ => sum_comm]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i, L a i * ξ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (g.nonneg _ _)
      _ = ξ := by rw [← sum_mul,g.row,one_mul]
  intro a v b
  rw [conv_assoc]
  change (∑ i, L a i * A i v) * B v b ≤
    ρ * (∑ i, L a i * conv A B i b) + ∑ i, L a i * E i v b
  rw [sum_mul,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_assoc,mul_left_comm ρ,← mul_add]
  exact mul_le_mul_of_nonneg_left (hm i v b) (g.nonneg a i)

def excess (A B F : Kernel V) (a : V) : ℝ :=
  ∑ b, ∑ v, if A a v * B v b > F a b then A a v * B v b else 0

theorem Majorized.discard (h : Majorized A B ρ ξ) {F : Kernel V}
    (hf : ∀ a b, 2 * (ρ * conv A B a b) ≤ F a b) (a : V) :
    excess A B F a ≤ 2 * ξ := by
  obtain ⟨E,h₀,he,hm⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he a) (by norm_num : (0:ℝ) ≤ 2))
  unfold excess
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro v _
  split
  next h => linarith [hf a b,hm a v b]
  exact mul_nonneg (by norm_num) (h₀ _ _ _)

theorem cheap_representation (h : Stochastic X K) (hD : 0 < D)
    (he : ∀ a, badMiddle K D a ≤ ξ) (a : V) :
    excess K (two K) (fun x y => 4*D⁻¹ * Q K x y) a ≤ 2 * ξ := by
  apply ((start h hD he).append h).discard _ a
  intro x y
  have he' := mul_le_mul_of_nonneg_left (cube_le_Q h x y) (inv_pos.mpr hD).le
  change 2 * (D⁻¹ * conv K (two K) x y) ≤ _
  linarith

theorem Q_middle (h : Stochastic X K) (hD : 0 < D)
    (he : ∀ a, badMiddle K D a ≤ ξ) (a : V) :
    badMiddle (Q K) (D/2) a ≤ 2 * ξ := by
  have ht := ((start h hD he).append (pad_stochastic h)).prepend (pad_stochastic h)
  rw [Q_left,Q_right] at ht
  apply ht.discard (F := fun x y => (D/2)⁻¹ * two (Q K) x y) _ a
  intro x y
  rw [inv_div,div_eq_mul_inv]
  change 2 * (D⁻¹ * two (Q K) x y) ≤ _
  exact le_of_eq (by ring)

end LinearCycles.Kernel
end
