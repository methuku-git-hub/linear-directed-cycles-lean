module

public import LinearCycles.OuterKeys

/-! Separate the decay in the lower endpoint from the exponential needed to pay for a ball at a smaller index. -/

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
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}

def Fading (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (a : V × V) :=
  ∀ z, (S.radius a:ℝ) < S.metric.dist a.1 z →
    ∑ q ∈ S.visiting D a z, S.tangent D B W a q ≤
      if S.metric.dist a.1 z ≤ S.horizon then exp (-(5*S.metric.dist a.1 z/2))
      else exp (-(70*S.horizon))

def discount (l : ℕ) := exp (-(9*(l:ℝ)/4))

def vicinity [Fintype V] (S : Scheme V) (v : V) (t : ℝ) :=
  univ.filter fun z => S.metric.dist v z ≤ t

structure Volume [Fintype V] (S : Scheme V) (A : ℝ) : Prop where
  wide : 16*A ≤ S.width
  bound : ∀ v t, 1 ≤ t → ((S.vicinity v t).card:ℝ) ≤ exp (A*t)

omit [DecidableEq I] in
theorem Controlled.fading (hg : S.Controlled N p c M) (hk : goal N/2 ≤ phase N p k)
    (hc : S.Affordable D (S.board N p c M k Z) s.item N) (hf : S.FarBound D s)
    (ha : S.valid a) :
    S.Fading D (S.board N p c M k Z) s.item a :=
  fun _ hd => hg.tangent_decay hk hc hf ha hd

theorem discount_pos (l : ℕ) : 0 < discount l := exp_pos _

omit [DecidableEq I] in
theorem Fading.remote_weight (hf : S.Fading D B W a)
    (ho : S.Ordered) (hw : 16*A ≤ S.width) (hl : l ≤ S.height)
    (hk : k ≤ l) (hr : S.remote a l k z) :
    ∑ q ∈ S.visiting D a z, S.tangent D B W a q ≤ discount l / exp (A*(4*k)) := by
  obtain ⟨hz,ht,hk'⟩ := hr
  have hd : 16*A*k ≤ (S.width:ℝ)*k :=
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
  refine (hf _ hz).trans ?_
  rw [discount,← exp_sub]
  split
  · rw [exp_le_exp]
    linarith only [ht,hk',hd]
  rw [exp_le_exp]
  have he : (l:ℝ) ≤ S.horizon := by
    refine (Nat.cast_le.mpr hl).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    exact_mod_cast (show 1 ≤ S.width by have := ho.wide; omega)
  have hu : (S.width:ℝ)*k ≤ S.horizon :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk.trans hl)) (Nat.cast_nonneg _)
  linarith only [he,hu,hd,Nat.cast_nonneg (α := ℝ) l]

omit [DecidableEq I] in
theorem Fading.remote_site (hf : S.Fading D B W a) (ho : S.Ordered) (hl : l ≤ S.height)
    (hr : S.remote a l 0 z) :
    ∑ q ∈ S.visiting D a z, S.tangent D B W a q ≤ discount l := by
  simpa using hf.remote_weight (A := 0) ho (by simp) hl (Nat.zero_le l) hr

end Scheme

end LinearCycles.ListChoice
end
