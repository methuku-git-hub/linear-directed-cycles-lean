module

public import LinearCycles.Eligible

/-! Distribution of minority mass to crossing arcs using the preceding
center's majority class. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

theorem preceding_law (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/4)
    (e a : V) : ∑ i ∈ Z, precedes T Z e a i = 1 := by
  unfold precedes
  rw [← sum_div,incoming_sum ht c h hb (by nlinarith)]
  exact div_self (mass_positive h hs e).ne'

theorem following_law (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/4)
    (e a : V) : ∑ j ∈ Z, follows T Z e a j = 1 := by
  unfold follows
  rw [← sum_div,outgoing_sum ht c h hb (by nlinarith)]
  exact div_self (mass_positive h hs e).ne'

theorem preceding_nonneg (h : Pruned X K τ T R) (hs : τ ≤ 1/4) (e a i : V) :
    0 ≤ precedes T Z e a i :=
  div_nonneg (sum_nonneg fun _ _ => share_nonneg h _ _ _) (mass_positive h hs e).le

theorem following_nonneg (h : Pruned X K τ T R) (hs : τ ≤ 1/4) (e a j : V) :
    0 ≤ follows T Z e a j :=
  div_nonneg (sum_nonneg fun _ _ => share_nonneg h _ _ _) (mass_positive h hs e).le

def colors (S : Finset V) (d : Prop) (Z : Finset V) :=
  Z.filter fun i => (i ∈ S ↔ d)

omit [Fintype V] in
theorem majority (Z S : Finset V) (g : V → ℝ) (hg : ∑ i ∈ Z, g i = 1) :
    ∃ d : Prop, 1/2 ≤ ∑ i ∈ colors S d Z, g i := by
  have he := sum_filter_add_sum_filter_not Z (fun i => i ∈ S) g
  rw [hg] at he
  by_cases h : 1/2 ≤ ∑ i ∈ Z with i ∈ S, g i
  · exact ⟨True,by simpa [colors] using h⟩
  exact ⟨False,by simp [colors]; linarith⟩

def assigned (T : Triple V) (Z S : Finset V) (e : V) (d : V → Prop) (a i j : V) :=
  if i ∈ colors S (d a) Z ∧ j ∈ colors S (¬ d a) Z then
    precedes T Z e a i * follows T Z e a j / ∑ u ∈ colors S (d a) Z, precedes T Z e a u
  else 0

theorem assigns (e : V) (S : Finset V) (d : V → Prop)
    (hd : ∀ a, 1/2 ≤ ∑ i ∈ colors S (d a) Z, precedes T Z e a i) (a : V) :
    ∑ i ∈ Z, ∑ j ∈ Z, assigned T Z S e d a i j =
      ∑ j ∈ colors S (¬d a) Z, follows T Z e a j := by
  have h₀ : 0 < ∑ i ∈ colors S (d a) Z, precedes T Z e a i := by linarith [hd a]
  rw [sum_comm]
  have e' : colors S (¬d a) Z = Z.filter (fun j => j ∈ colors S (¬d a) Z) := by
    ext j; simp [colors]
  conv_rhs => rw [e',sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ colors S (¬d a) Z
  · simp only [assigned,h,and_true,ite_true,← sum_filter]
    have e₁ : Z.filter (fun i => i ∈ colors S (d a) Z) = colors S (d a) Z := by
      ext i; simp [colors]
    rw [e₁,← sum_div,← sum_mul,mul_div_cancel_left₀ _ h₀.ne']
  simp [assigned,h]



theorem assigns_nonnegative (h : Pruned X K τ T R) (hs : τ ≤ 1/4)
    (e : V) (S : Finset V) (d : V → Prop) (a i j : V) : 0 ≤ assigned T Z S e d a i j := by
  unfold assigned
  split
  · exact div_nonneg (mul_nonneg (preceding_nonneg h hs _ _ _) (following_nonneg h hs _ _ _))
      (sum_nonneg fun _ _ => preceding_nonneg h hs _ _ _)
  exact le_rfl

theorem assigns_budget (h : Pruned X K τ T R) (hs : τ ≤ 1/4)
    (e : V) (S : Finset V) (d : V → Prop)
    (hd : ∀ a, 1/2 ≤ ∑ i ∈ colors S (d a) Z, precedes T Z e a i) (i j : V) :
    ∑ a, assigned T Z S e d a i j ≤ 4 * arcWeight T Z e i j := by
  have h₀ := mass_positive h hs e
  have h₁ : 1/2 ≤ mass T e := le_trans (by linarith : 1/2 ≤ 1-2*τ) (h.mass e)
  have he (a : V) : assigned T Z S e d a i j ≤
      4 * (right (share T Z) i a * left (share T Z) a j / mass T e) := by
    have hn : 0 ≤ right (share T Z) i a := sum_nonneg fun _ _ => share_nonneg h _ _ _
    have hm : 0 ≤ left (share T Z) a j := sum_nonneg fun _ _ => share_nonneg h _ _ _
    rw [assigned]
    split
    · have hl : 0 < ∑ u ∈ colors S (d a) Z, precedes T Z e a u := by linarith [hd a]
      refine le_trans (b := 2 * (precedes T Z e a i * follows T Z e a j)) ?_ ?_
      · rw [div_le_iff₀ hl]
        have hx := mul_nonneg (preceding_nonneg (Z := Z) h hs e a i)
          (following_nonneg (Z := Z) h hs e a j)
        linarith [mul_le_mul_of_nonneg_left (hd a) hx]
      rw [precedes,follows,div_mul_div_comm]
      field_simp
      linarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hn hm)]
    positivity
  refine (sum_le_sum (s := univ) fun a _ => he a).trans_eq ?_
  rw [← mul_sum,← sum_div]
  rfl

theorem assigns_support (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    {r : ℕ} (hg : Span X r K) (e : V) (S : Finset V) (d : V → Prop) (a i j : V)
    (he : assigned T Z S e d a i j ≠ 0) :
    i ∈ Z ∧ j ∈ Z ∧ ¬ (i ∈ S ↔ j ∈ S) ∧ i ∈ around X (3*r) a ∧
      j ∈ around X (3*r) a ∧ 0 < arcWeight T Z e i j := by
  have hτ : τ^2 ≤ 1/2 := by nlinarith
  have hm := mass_positive h (by linarith) e
  have hh : i ∈ colors S (d a) Z ∧ j ∈ colors S (¬d a) Z := by
    by_contra hn; exact he (ite_eq_right hn)
  have h₁ : 0 < right (share T Z) i a := by
    have h₀ : 0 ≤ right (share T Z) i a := sum_nonneg fun _ _ => share_nonneg h _ _ _
    exact lt_of_le_of_ne h₀ fun h' => he (by simp [assigned,precedes,← h'])
  have h₂ : 0 < left (share T Z) a j := by
    have h₀ : 0 ≤ left (share T Z) a j := sum_nonneg fun _ _ => share_nonneg h _ _ _
    exact lt_of_le_of_ne h₀ fun h' => he (by simp [assigned,follows,← h'])
  have hq : Q K i a ≠ 0 := fun hz => by
    have hu := (share_upper c h hk hb hτ i a).2
    rw [hz,mul_zero] at hu; exact (not_lt_of_ge hu) h₁
  have hq' : Q K a j ≠ 0 := fun hz => by
    have hu := (share_upper c h hk hb hτ a j).1
    rw [hz,mul_zero] at hu; exact (not_lt_of_ge hu) h₂
  simp only [colors,mem_filter] at hh
  refine ⟨hh.1.1,hh.2.1,by tauto,mem_around.mpr (reverse_underlying (hg.Q.under _ _ hq)),
    mem_around.mpr (hg.Q.under _ _ hq'),div_pos ?_ hm⟩
  refine lt_of_lt_of_le (mul_pos h₁ h₂) (single_le_sum
    (f := fun v => right (share T Z) i v * left (share T Z) v j) ?_ (mem_univ a))
  exact fun _ _ => mul_nonneg (sum_nonneg fun _ _ => share_nonneg h _ _ _)
    (sum_nonneg fun _ _ => share_nonneg h _ _ _)

end LinearCycles.Kernel
end
