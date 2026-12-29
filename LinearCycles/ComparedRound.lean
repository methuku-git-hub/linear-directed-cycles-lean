module

public import LinearCycles.NormalizationBound

/-! From the two input moments, a matching bound and deletion of accepted families, obtain the score increment for the actual sequence of boards. -/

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

def statistic (S : Scheme V) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (s : State I V Ω) (T : I → V → ℝ) (B : Board V) (N : ℕ) (p : ℝ)
    (G : Key V → Proposals Ω → ℝ) (a : V × V) (x : Proposals Ω) :=
  S.proxy D B s.item N p x (S.multiplierAt D P T N (correction P B.signal G) x)
    (nextSignal P B.signal G x) a

theorem Controlled.compared [Fintype V] (hc : S.Controlled N p c M)
    (ht : D.Pins T N) (hs : D.Principal T S.metric N p (c*S.multiplier) S.fog k s)
    (ha : D.Trial s p) (hg : S.Growth D A) (hC : 0 ≤ C) (hu : S.normalizationFactor A C ≤ M)
    (hk : goal N/2 ≤ phase N p k) (hl : goal N/2 ≤ phase N p (k+1))
    (hm : ∀ q ∈ S.rows D a, ∃ m, S.Moments D q (independent ha.law) Z G m C
      (theta N p (c*S.multiplier) k))
    (hr : D.Removed s t (served x H) f)
    (hw : ∀ q, t.item q ≤ S.updated D (independent ha.law) T N
      (correction (independent ha.law) Z G) x s.item q)
    (hp : S.paid D (S.board N p c M k Z) s.item N p H) :
    S.score D (S.board N p c M (k+1) (nextSignal (independent ha.law) Z G x)) t.item a -
      S.score D (S.board N p c M k Z) s.item a ≤
      S.statistic D (independent ha.law) s T (S.board N p c M k Z) N p G a x := by
  refine hc.updated_shift hk hl hr rfl ?_ hw hp
  intro q hq
  obtain ⟨_,h⟩ := hm q hq
  exact h.normalized hg hC (mem_rows.mp hq).1 (hs.load hc.1 ht ha) (hc.1.theta_nn k) hu

end Scheme

end LinearCycles.ListChoice
end
