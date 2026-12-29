module

public import LinearCycles.OmittedHits
public import LinearCycles.SoftDistance

/-! A linear bound on the sites of one list in any metric ball controls the number of rooted tests at one index. -/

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

def inside (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (v : V) (u : ℝ) :=
  (D.foot q).filter fun z => S.metric.dist v z ≤ u

structure Growth (S : Scheme V) (D : Lists I V Ω) (A : ℝ) : Prop where
  large : 2 ≤ A
  bound : ∀ q v u, 1 ≤ u → ((S.inside D q v u).card:ℝ) ≤ A*u

def atLevel (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (h : ℕ) :=
  (S.tests D q).filter fun b => h ∈ S.steps b

def erasedAt (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) (h : ℕ) :=
  (S.tests D q).filter fun b => h ∈ S.omittedSet a b

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem radius_one (ha : S.valid a) : 1 ≤ (S.radius a:ℝ) := by
  have hh := (radius_bounds ha).1
  have hl := S.large
  exact_mod_cast (show 1 ≤ S.radius a by omega)

theorem level_one (hh : h ∈ S.levels) : 1 ≤ (h:ℝ) := by
  have := level_pos hh
  exact_mod_cast (show 1 ≤ h by omega)

theorem second_inside (hb : b ∈ S.atLevel D q h) : b.2 ∈ S.inside D q b.1 h := by
  obtain ⟨ht,hh⟩ := mem_filter.mp hb
  obtain ⟨hv,_,_,hs⟩ := mem_tests.mp ht
  have hi : (S.radius b:ℝ) < h := by exact_mod_cast (mem_filter.mp hh).2
  refine mem_filter.mpr ⟨hs,?_⟩
  change S.gap b ≤ (h:ℝ)
  linarith only [(radius_bounds hv).2,hi,show 0 ≤ S.gap b from S.metric.nn _ _]

theorem Growth.roots (hg : S.Growth D A) (hh : h ∈ S.levels)
    (hj : J ⊆ S.atLevel D q h) (he : ∀ b ∈ J, b.1 ∈ E) :
    (J.card:ℝ) ≤ E.card * (A*h) := by
  have hs : J ⊆ E.biUnion (fun v => (S.inside D q v h).image (fun z => (v,z))) := by
    intro b hb
    exact mem_biUnion.mpr ⟨b.1,he b hb,mem_image.mpr ⟨b.2,second_inside (hj hb),rfl⟩⟩
  have ht := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at ht
  refine ht.trans ((sum_le_sum fun v _ =>
    (Nat.cast_le (α := ℝ) |>.mpr card_image_le).trans (hg.bound q v h (level_one hh))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem erased_level (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) (h : ℕ) :
    S.erasedAt D a q h ⊆ S.atLevel D q h := by
  intro b hb
  obtain ⟨hv,hh⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hv,(mem_filter.mp hh).1⟩

theorem erased_root (hb : b ∈ S.erasedAt D a q h) :
    b.1 ∈ S.inside D q a.1 ((S.radius a:ℝ) + S.width*(h:ℝ)) := by
  obtain ⟨ht,hh⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨(mem_tests.mp ht).2.2.1,?_⟩
  have he := (mem_filter.mp hh).2
  rw [omitAt] at he
  split at he
  next hv => rw [hv,S.metric.self]; positivity
  exact he.trans (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity)))

theorem Growth.erased (hg : S.Growth D A) (ha : S.valid a) (hh : h ∈ S.levels)
    (q : Item Ω) :
    ((S.erasedAt D a q h).card:ℝ) ≤ A^2*(1+S.width) * S.radius a * (h:ℝ)^2 := by
  have hs := radius_one ha
  have hn := level_one hh
  have hp : 0 ≤ A := by linarith only [hg.large]
  have he : (S.radius a:ℝ) + S.width*(h:ℝ) ≤ (1+S.width)*(S.radius a:ℝ)*h := by
    have hw := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (S.width:ℝ) * h)
    linarith only [hw,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) (S.radius a))]
  refine (hg.roots hh (S.erased_level D a q h) (fun _ hb => erased_root hb)).trans ?_
  have ht := (hg.bound q a.1 _ (hs.trans (le_add_of_nonneg_right (by positivity)))).trans
    (mul_le_mul_of_nonneg_left he hp)
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ A*(h:ℝ))).trans_eq (by ring)

end Scheme

end LinearCycles.ListChoice
end
