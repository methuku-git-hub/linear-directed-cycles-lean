module

public import LinearCycles.ReturnJoin
public import LinearCycles.ReturnBlend

/-! The return estimates are stable under the two choices of itinerary used for the kernel. -/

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

theorem split_measure (s : Itinerary X K Y) (t : Itinerary X L Y) (p : Y → Counts)
    (f : Counts → ℝ) (u v : V) :
    (s.either t).paths.measure (fun z => f (test (s.either t) p z)) u v =
      (s.paths.measure (fun z => f (test s p z)) u v +
       t.paths.measure (fun z => f (test t p z)) u v)/2 := by
  change (s.paths.coin t.paths).measure (fun z => f (count p (Sum.elim s.parts t.parts z))) u v = _
  simp only [Paths.measure,Fintype.sum_sum_type,Paths.coin,Paths.coinValue,
    Sum.elim_inl,Sum.elim_inr,div_mul_eq_mul_div,← Finset.sum_div,add_div,test]

theorem split_bill (s : Itinerary X K Y) (t : Itinerary X L Y) (p : Y → Counts)
    (f : Counts → ℝ) :
    (s.either t).paths.bill (fun z => f (test (s.either t) p z)) =
      (s.paths.bill (fun z => f (test s p z)) + t.paths.bill (fun z => f (test t p z)))/2 := by
  simp only [Paths.bill,split_measure,← Finset.sum_div,sum_add_distrib]

theorem half_le {a b c : ℝ} (h : a ≤ c) (k : b ≤ c) : (a+b)/2 ≤ c := by linarith

theorem Limited.either (h : Limited s p M δ) (k : Limited t p M δ) :
    Limited (s.either t) p M δ := by
  unfold Limited at *
  constructor
  · rw [split_bill s t p Counts.seen]
    exact half_le h.seen k.seen
  · intro u v
    rw [split_measure s t p Counts.wide]
    exact half_le (h.wide _ _) (k.wide _ _)
  · intro u
    simp only [row,split_measure s t p Counts.front,← Finset.sum_div,sum_add_distrib]
    exact half_le (h.front u) (k.front u)
  · intro v
    simp only [col,split_measure s t p Counts.back,← Finset.sum_div,sum_add_distrib]
    exact half_le (h.back v) (k.back v)
  rw [split_bill s t p Counts.cost]
  exact half_le h.cost k.cost

theorem limited_choice {F : I → Kernel V} {w : I → ℝ} (D : ∀ i, Itinerary X (F i) Y)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (h : ∀ i, Limited (D i) p M δ) :
    Limited (Itinerary.choose D hw hn) p M δ :=
  mix_bound (fun i => (D i).paths) hw hn (fun i => test (D i) p) h

end Returns
end LinearCycles.Sampling
end
