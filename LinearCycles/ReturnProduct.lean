module

public import LinearCycles.ReturnMixture

/-! Apply the concatenation and mixture estimates through two full turns. The degree 191 is a convenient common polynomial bound for the six stages of concatenation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

variable {s : Itinerary X K Y} {t : Itinerary X L Y} {p : Y → Counts}
    {N : ℝ} {j k : ℕ}

theorem Limited.raise (h : Limited s p (N^j) δ) (hn : 4 ≤ N)
    (hδ : 0 ≤ δ) (hj : j ≤ k) : Limited s p (N^k) δ :=
  Bounds.enlarge h hδ (pow_le_pow_right₀ (by linarith : 1 ≤ N) hj)

theorem Limited.double (h : Limited s p (N^j) δ) (g : Limited t p (N^j) δ)
    (hn : 4 ≤ N) (hδ : 0 ≤ δ) : Limited (s.append t) p (N^(2*j+1)) δ := by
  refine Bounds.enlarge (h.append g (one_le_pow₀ (by linarith)) hδ) hδ ?_
  rw [pow_succ N (2*j),mul_comm 2 j,pow_mul,mul_comm 4]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

variable {F : I → Kernel V} {a : I} {len : I → ℕ} {w : I → ℝ}
    (h : Chosen X len w F a) (D : ∀ i : Subtype (Retain w len), Itinerary X (F i.val) Y)

theorem double_turn (hn : 4 ≤ N) (hδ : 0 ≤ δ) (hd : ∀ i, Limited (D i) p (N^2) δ)
    (ht : Limited t p (N^2) δ) :
    let m := (Itinerary.product h D t).passage
    Limited (m.append m) p (N^191) δ := by
  let s := Itinerary.product h D t
  have h₁ : Limited (Itinerary.first h D) p (N^2) δ :=
    limited_choice D (Itinerary.rate h) (normalize_sum h.mass_pos) hd
  have h₂ := h₁.double (hd ⟨a,h.selected⟩) hn hδ
  have h₃ : Limited s p (N^11) δ := h₂.double (ht.raise hn hδ (by decide : 2 ≤ 5)) hn hδ
  have h₄ : Limited s.side p (N^47) δ :=
    (h₃.raise hn hδ (by decide : 11 ≤ 47)).either
      ((h₃.raise hn hδ (by decide : 11 ≤ 23)).double (h₃.double h₃ hn hδ) hn hδ)
  have h₅ : Limited s.passage p (N^95) δ := h₄.double h₄ hn hδ
  exact h₅.double h₅ hn hδ

def costAt (s : Itinerary X K Y) (f : Y → Counts) (a b : s.Ω) :=
  (count f (s.parts a ++ s.parts b)).cost

theorem paired_bound {s : Itinerary X K Y} {f : V → Y → Counts}
    (hs : ∀ v, Limited (s.append s) (f v) M δ) :
    (s.paths.join s.paths).bill (fun z => ∑ v, costAt s (f v) z.2.1 z.2.2) ≤
      Fintype.card V * (M*δ) := by
  have he : (s.paths.join s.paths).bill (fun z => ∑ v, costAt s (f v) z.2.1 z.2.2) =
      ∑ v, (s.append s).paths.bill (fun z => (test (s.append s) (f v) z).cost) := by
    simp only [Paths.bill,Paths.measure,Finset.mul_sum]
    conv_lhs =>
      arg 2; ext u
      arg 2; ext w
      rw [sum_comm]
    conv_lhs =>
      arg 2; ext u
      rw [sum_comm]
    rw [sum_comm]
    rfl
  rw [he]
  exact (sum_le_sum (fun v _ => (hs v).cost)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

end Returns
end LinearCycles.Sampling
end
