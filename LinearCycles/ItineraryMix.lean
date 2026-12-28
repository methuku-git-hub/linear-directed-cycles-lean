module

public import LinearCycles.Itinerary

/-! A weighted choice of recorded walks has the corresponding average loss and cost. Concatenating two independent one-or-three-step choices incurs a factor of four in these estimates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Itinerary
variable (s : Itinerary X K B) (t : Itinerary X L B)
    {f : B → ℝ} {n l : ℕ}

def either : Itinerary X (mix K L) B where
  Ω := s.Ω ⊕ t.Ω
  paths := s.paths.coin t.paths
  parts := Sum.elim s.parts t.parts

theorem either_width (hs : s.width n) (ht : t.width n) : (s.either t).width n := by
  rintro (x|y)
  · exact hs x
  exact ht y

theorem either_bill (f : B → ℝ) : (s.either t).bill f = (s.bill f + t.bill f)/2 := by
  have he : (s.either t).cost f = Sum.elim (s.cost f) (t.cost f) := by
    funext z
    cases z <;> rfl
  rw [bill,he]
  exact s.paths.coin_bill t.paths _ _

def side : Itinerary X (Q K) B := s.either (s.append (s.append s))
def passage : Itinerary X (two (Q K)) B := s.side.append s.side

theorem passage_width (hs : s.width n) : s.passage.width ((n+(n+n))+(n+(n+n))) := by
  have hw : s.side.width (n+(n+n)) := s.either_width _
    (fun z => (hs z).trans (by omega)) (s.append_width _ hs (s.append_width _ hs hs))
  exact s.side.append_width _ hw hw

theorem passage_loss : s.passage.loss ≤ 4*s.loss := s.paths.passage_loss

theorem passage_bill (hf : ∀ z, 0 ≤ f z) : s.passage.bill f ≤ 4*s.bill f := by
  have h : s.side.bill f ≤ 2*s.bill f := by
    refine (s.either_bill (s.append (s.append s)) f).trans_le ?_
    linarith only [s.append_bill s hf,s.append_bill (s.append s) hf]
  exact (s.side.append_bill s.side hf).trans (by linarith only [h])

variable {F : I → Kernel V} (D : ∀ i, Itinerary X (F i) B) {w : I → ℝ}
  (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)

def choose (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) : Itinerary X (blend w F) B where
  Ω := (i : I) × (D i).Ω
  paths := Paths.mixture (fun i => (D i).paths) hw hn
  parts z := (D z.1).parts z.2

theorem choose_width (hs : ∀ i, (D i).width n) : (choose D hw hn).width n :=
  fun z => hs z.1 z.2

theorem choose_loss (hs : ∀ i, (D i).loss ≤ b) : (choose D hw hn).loss ≤ b := by
  refine (Paths.mixture_loss (fun i => (D i).paths) hw hn).trans_le ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i)).trans_eq ?_
  rw [← Finset.sum_mul,hn,one_mul]

theorem choose_bill (hs : ∀ i, (D i).bill f ≤ b) : (choose D hw hn).bill f ≤ b := by
  refine (Paths.mixture_bill (fun i => (D i).paths) hw hn (fun i => (D i).cost f)).trans_le ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i)).trans_eq ?_
  rw [← Finset.sum_mul,hn,one_mul]

end Itinerary

end LinearCycles.Sampling
end
