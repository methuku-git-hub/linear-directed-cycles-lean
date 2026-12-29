module

public import LinearCycles.ComparedRound

/-! Construct the finite descending sequence of common distance levels. The order at a given level will be decreasing in the test radius. -/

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

def previous (h : ℕ) := ⌈20 * log (1+(h:ℝ))^2⌉₊

structure Chain (J H : ℕ) (L : Finset ℕ) : Prop where
  low : ∀ h ∈ L, J < h
  high : ∀ h ∈ L, h ≤ H
  top : J < H → H ∈ L
  lower : ∀ h ∈ L, previous h < h
  closed : ∀ h ∈ L, J < previous h → previous h ∈ L
  consecutive : ∀ h ∈ L, ∀ l ∈ L, l < h → l ≤ previous h

theorem chain_exists (hd : ∀ h > J₀, previous h < h) (H : ℕ) :
    ∃ L, Chain J₀ H L := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    by_cases hh : J₀ < H
    · obtain ⟨L,hl⟩ := ih (previous H) (hd H hh)
      have hmax (k) (hk : k ∈ L) : k < H := (hl.high k hk).trans_lt (hd H hh)
      refine ⟨insert H L,?_,?_,fun _ => mem_insert_self _ _,?_,?_,?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact hh
        exact hl.low k hk
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact le_rfl
        exact (hmax k hk).le
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact hd _ hh
        exact hl.lower k hk
      · intro k hk hp
        refine mem_insert_of_mem ?_
        rcases mem_insert.mp hk with rfl|hk
        · exact hl.top hp
        exact hl.closed k hk hp
      intro k hk l hl' he
      rcases mem_insert.mp hl' with rfl|hlmem
      · rcases mem_insert.mp hk with rfl|hk
        · exact False.elim (lt_irrefl _ he)
        exact False.elim (not_lt.mpr (hmax _ hk).le he)
      rcases mem_insert.mp hk with rfl|hk
      · exact hl.high _ hlmem
      exact hl.consecutive k hk l hlmem he
    exact ⟨∅,by constructor <;> simp [hh]⟩

structure Ordered (S : Scheme V) : Prop where
  wide : 5 ≤ S.width
  top : S.height ∈ S.levels
  lower : ∀ h ∈ S.levels, previous h < h
  closed : ∀ h ∈ S.levels, S.base < previous h → previous h ∈ S.levels
  consecutive : ∀ h ∈ S.levels, ∀ l ∈ S.levels, l < h → l ≤ previous h

theorem ordered_exists (g : Gauge V) (hj : 16 ≤ J₀) (hw : 5 ≤ w₀)
    (hh : J₀ < H₀) (hd : ∀ h > J₀, previous h < h) :
    ∃ S : Scheme V, S.metric = g ∧ S.base = J₀ ∧ S.height = H₀ ∧ S.width = w₀ ∧ S.Ordered := by
  obtain ⟨L,hl⟩ := chain_exists hd H₀
  exact ⟨⟨g,J₀,H₀,w₀,L,hj,hl.low,hl.high⟩,rfl,rfl,rfl,rfl,hw,hl.top hh,
    hl.lower,hl.closed,hl.consecutive⟩

def keyed (S : Scheme V) (j : Key V) := S.valid j.1 ∧ j.2 ∈ S.steps j.1

def rank (S : Scheme V) (j : Key V) := j.2*(j.2+1)+(j.2-S.radius j.1)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem full_keyed (hh : ι ∈ (S.full D q).keys) : S.keyed ι :=
  ⟨(key_full.mp hh).1.1,(key_full.mp hh).2⟩

theorem smaller (S : Scheme V) (hl : ι.2 < κ.2) : S.rank ι < S.rank κ := by
  have hh : ι.2 * (ι.2+1) + ι.2 < κ.2*(κ.2+1) := by
    nlinarith only [Nat.succ_le_of_lt hl]
  unfold rank
  omega

theorem wider (hl : ι.2 = κ.2) (hi : S.radius ι.1 < ι.2)
    (hs : S.radius κ.1 < S.radius ι.1) : S.rank ι < S.rank κ := by
  unfold rank
  rw [hl]
  omega

end Scheme

end LinearCycles.ListChoice
end
