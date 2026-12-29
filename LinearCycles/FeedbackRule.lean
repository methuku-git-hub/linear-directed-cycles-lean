module

public import LinearCycles.RankRecursion

/-! Each insertion changes the unnormalized numerator. Center the weighted sum on the whole proposal law before evaluating the energy difference. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {G' : Key V → Proposals Ω → ℝ} {r' : Key V → ℝ}

def added (S : Scheme V) (D : Lists I V Ω) (j : Key V) (q : Item Ω)
    (r : Key V → ℝ) (x : Proposals Ω) :=
  (S.stage D j.1 q j.2).numerator D q r x -
    (S.stage D j.1 q (previous j.2)).numerator D q r x

def insertion (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (G : Key V → Proposals Ω → ℝ) (j : Key V) (x : Proposals Ω) :=
  ∑ q ∈ S.rows D j.1, S.tangent D B W j.1 q * S.added D j q (correction P B.signal G x) x

def rule (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (G : Key V → Proposals Ω → ℝ) (j : Key V) :=
  if S.keyed j then S.insertion D B W P G j else 0

def inputs (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) := S.solve (S.rule D B W P)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem numerator_eq (hr : ∀ j ∈ R.keys, r j = r' j) (D : Lists I V Ω) (q : Item Ω)
    (x : Proposals Ω) : R.numerator D q r x = R.numerator D q r' x := by
  have hh := Capped.raw_change R.keys r r' (R.hit D q x)
  rw [sum_eq_zero (fun j hj => by rw [hr _ hj,sub_self,abs_zero]),mul_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem Ordered.added_eq (ho : S.Ordered) (hj : S.keyed ι)
    (hr : ∀ j, S.rank j < S.rank ι → r j = r' j) (D : Lists I V Ω)
    (q : Item Ω) (x : Proposals Ω) :
    S.added D ι q r x = S.added D ι q r' x := by
  have he : ∀ j ∈ (S.stage D ι.1 q ι.2).keys, r j = r' j :=
    fun j h => hr j (ho.earlier h)
  have hh := (ho.lower ι.2 (mem_filter.mp hj.2).1).le
  exact congrArg₂ (· - ·) (numerator_eq he D q x)
    (numerator_eq (fun j h => he j ((stage_mono hh).2 h)) D q x)

theorem correction_eq (hG : G ι = G' ι) (P : Law (Proposals Ω))
    (Z : V × V → ℕ → ℝ) (x : Proposals Ω) :
    correction P Z G x ι = correction P Z G' x ι := by
  obtain ⟨a,h⟩ := ι
  simp only [correction,shift,contribution,nextSignal,hG]

theorem Ordered.determined (ho : S.Ordered) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (P : Law (Proposals Ω)) : S.Determined (S.rule D B W P) := by
  intro j G G' he
  unfold rule
  split
  next hj =>
    funext x
    exact sum_congr rfl fun q _ => congrArg (_ * ·) (ho.added_eq hj
      (fun i hi => correction_eq (he i hi) P B.signal x) D q x)
  rfl

theorem Ordered.inputs_eq (ho : S.Ordered) (hj : S.keyed ι) (D : Lists I V Ω)
    (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω)) :
    S.inputs D B W P ι = S.insertion D B W P (S.inputs D B W P) ι := by
  exact ((ho.determined D B W P).solution ι).trans (ite_eq_left hj)

theorem Ordered.inputs_unique (ho : S.Ordered) (he : ∀ j, G j = S.rule D B W P G j) :
    G = S.inputs D B W P := (ho.determined D B W P).unique he

end Scheme

end LinearCycles.ListChoice
end
