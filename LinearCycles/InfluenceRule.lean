module

public import LinearCycles.InsertedVector

/-! Define vectors by the same order as the feedback. The distant insertion uses all remaining terms and creates no new correction. -/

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
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}

def interval (S : Scheme V) (D : Lists I V Ω) (j : Key V) (q : Item Ω) :=
  (S.stage D j.1 q j.2).extra (S.stage D j.1 q (previous j.2))

def distant (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :=
  (S.keep D a q).extra (S.stage D a q S.height)

def combine (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (a : V × V) (R : Item Ω → Retained V) (b : Key V → V → ℝ) (v : V) :=
  12 * ∑ q ∈ S.rows D a, S.tangent D B W a q * (R q).vector b v

def vectorRule (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (b : Key V → V → ℝ) (j : Key V) :=
  if S.keyed j then S.combine D B W j.1 (S.interval D j) b else 0

def vectors (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) :=
  S.solve (S.vectorRule D B W)

def tailVector (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (a : V × V) :=
  S.combine D B W a (S.distant D a) (S.vectors D B W)

def listVector (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (q : Item Ω) :=
  (S.full D q).vector (S.vectors D B W)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem interval_earlier (ho : S.Ordered) (hh : β ∈ (S.interval D ι q).keys) :
    β ∈ (S.full D q).keys ∧ S.rank β < S.rank ι := by
  have hj : β ∈ (S.stage D ι.1 q ι.2).keys := (mem_sdiff.mp hh).1
  exact ⟨keep_keys ((S.keep_stage D _ q _).2 hj),ho.earlier hj⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem distant_full (hh : β ∈ (S.distant D a q).keys) : β ∈ (S.full D q).keys :=
  keep_keys (mem_sdiff.mp hh).1

omit [DecidableEq I] in
theorem Ordered.vector_determined (ho : S.Ordered) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) : S.Determined (S.vectorRule D B W) := by
  intro j f g h
  unfold vectorRule
  split
  · funext v
    refine congrArg ((12:ℝ) * ·) (sum_congr rfl fun q _ => congrArg (S.tangent D B W j.1 q * ·) ?_)
    exact congrFun (Retained.vector_eq (fun _ hj => h _ (interval_earlier ho hj).2)) v
  rfl

omit [DecidableEq I] in
theorem Ordered.vector_eq (ho : S.Ordered) (hi : S.keyed ι)
    (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) :
    S.vectors D B W ι = S.combine D B W ι.1 (S.interval D ι) (S.vectors D B W) :=
  ((ho.vector_determined D B W).solution ι).trans (ite_eq_left hi)

omit [DecidableEq I] in
theorem combine_nn (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q)
    (ht : ∀ q ∈ S.rows D a, ∀ j ∈ (H₁ q).keys, ∀ v, 0 ≤ b₁ j v) (v : V) :
    0 ≤ S.combine D B W a H₁ b₁ v :=
  mul_nonneg (by norm_num) (sum_nonneg fun q hq => mul_nonneg (tangent_nn hB hw S D a q)
    (Retained.vector_nn (ht q hq) v))

omit [DecidableEq I] in
theorem vectors_nn (ho : S.Ordered) (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q)
    (D : Lists I V Ω) (hi : S.keyed ι) (v : V) :
    0 ≤ S.vectors D B W ι v := by
  induction hn : S.rank ι using Nat.strong_induction_on generalizing ι v with
  | h n ih =>
    rw [ho.vector_eq hi]
    refine combine_nn hB hw (fun q _ j hj z => ?_) v
    have he := interval_earlier ho hj
    exact ih _ (he.2.trans_eq hn) (full_keyed he.1) z rfl

end Scheme

end LinearCycles.ListChoice
end
