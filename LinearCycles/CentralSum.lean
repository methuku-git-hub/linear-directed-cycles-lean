module

public import LinearCycles.CentralKeys

/-! Summing all same-root influences costs at most one twenty-fourth of the target for a sufficiently large base radius. -/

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

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem CenteredAt.shell_cost (hy : S.CenteredAt D q a h Y₁) (hg : S.Growth D A)
    (hc : 0 ≤ C) (hn : 1 ≤ n₀)
    (he : ∀ j ∈ Y₁, c₁ j ≤ C * psi (S.radius j.1)) :
    (∑ j ∈ Y₁.filter (fun j => S.shell j = n₀), c₁ j) ≤
      A*C*(n₀:ℝ)*psi (8*n₀) := by
  have hp := (psi_range (u := 8*n₀)).1
  refine le_trans (b := ∑ _j ∈ Y₁.filter (fun j => S.shell j = n₀), C * psi (8*n₀))
    (sum_le_sum fun j hj => ?_) ?_
  · obtain ⟨hj,hh⟩ := mem_filter.mp hj
    simpa only [hy.radius hj,hh] using he j hj
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hy.count hg hn) (by positivity : 0 ≤ C * psi (8*n₀))).trans_eq
    (by ring)

theorem CenteredAt.total (hy : S.CenteredAt D q a h Y₁) (hg : S.Growth D A)
    (ha : S.valid a) (hb : 24*A ≤ S.base) (hc : 0 ≤ C)
    (he : ∀ j ∈ Y₁, c₁ j ≤ C * psi (S.radius j.1)) :
    (∑ j ∈ Y₁, c₁ j) ≤ C * psi (S.radius a) / 24 := by
  have hi : 2 ≤ S.radius a := by have := (radius_bounds ha).1; have := S.large; omega
  have hh : ∀ n ∈ Y₁.image S.shell, S.radius a < n := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact hy.later hj
  have hp : 0 ≤ A := by linarith only [hg.large]
  have hu := root_series hi hh (mul_nonneg hp hc)
  rw [← sum_fiberwise_of_maps_to (s := Y₁) (t := Y₁.image S.shell)
    (g := S.shell) (fun _ hj => mem_image_of_mem _ hj)]
  refine (sum_le_sum (fun n hn => hy.shell_cost hg hc (by have := hh n hn; omega) he)).trans
    (hu.trans ?_)
  have ht : 24*A ≤ S.radius a :=
    hb.trans (Nat.cast_le.mpr (radius_bounds ha).1)
  have hs : 0 < (S.radius a:ℝ) := zero_lt_one.trans_le (radius_one ha)
  rw [div_le_div_iff₀ hs (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right ht
    (mul_nonneg hc (psi_range (u := S.radius a)).1.le)]

theorem Ordered.central_charge (ho : S.Ordered) (hi : S.keyed ι)
    (hg : S.Growth D A) (hb : 24*A ≤ S.base) (hc : 0 ≤ C)
    (he : ∀ j, S.keyed j → S.rank j < S.rank ι → j.2 = ι.2 →
      c₁ j ≤ C * psi (S.radius j.1)) (q : Item Ω) :
    (∑ j ∈ central (S.interval D ι q) ι.1, c₁ j) ≤ C * psi (S.radius ι.1) / 24 := by
  have hh := ho.central_at hi D q
  refine hh.total hg hi.1 hb hc fun j hj => ?_
  have hs := interval_earlier ho (mem_filter.mp hj).1
  exact he _ (full_keyed hs.1) hs.2 (hh.index j hj)

end Scheme

end LinearCycles.ListChoice
end
