module

public import LinearCycles.Compatible

/-! Row and column counts after giving a match freedom to move two
positions within the ordered exits at a center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type}

def row (S : Finset (Cell E)) (i : E) := S.filter fun q => q.1 = i
def col (S : Finset (Cell E)) (j : E) := S.filter fun q => q.2 = j

theorem incidence (S : Finset (Cell E)) (p : Cell E) :
    (singles S p).card ≤ (row S p.1).card + (col S p.2).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro q hq
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  exact mem_union.mpr (h.imp (fun e => mem_filter.mpr ⟨hq,e.symm⟩)
    (fun e => mem_filter.mpr ⟨hq,e.symm⟩))

theorem price {α β : Type} {D : Finset α} {F : α → Finset β} {S : Finset β} (k : ℕ)
    (hs : ∀ b ∈ S, ∃ a ∈ D, b ∈ F a) (hf : ∀ a ∈ D, (F a).card ≤ k) :
    S.card ≤ D.card * k := by
  have h : S ⊆ D.biUnion F := fun b hb => mem_biUnion.mpr (hs b hb)
  refine le_trans ((card_le_card h).trans card_biUnion_le) ?_
  simpa using (sum_le_sum hf : (∑ a ∈ D, (F a).card) ≤ ∑ _a ∈ D, k)

variable [Fintype E] {V : Type} (src dst : E → V)

theorem cells_incidence (π : Perm E) (hπ : ∀ i, src (π i) = dst i)
    (M : ℕ) (hm : ∀ j, (exits src (src j)).card ≤ M)
    (S : Finset (Cell E)) (hs : S ⊆ cells src dst) (p : Cell E) :
    (singles S p).card ≤ 2*M := by
  have hr : (row S p.1).card ≤ (exits src (src (π p.1))).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_univ _,by rw [hπ,← he]; exact (mem_filter.mp (hs ha)).2⟩
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  have hc : (col S p.2).card ≤ (exits src (src p.2)).card := by
    refine card_le_card_of_injOn (fun a => π a.1) ?_ ?_
    · intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_univ _,by rw [hπ,← he]; exact (mem_filter.mp (hs ha)).2.symm⟩
    intro a ha b hb e
    exact Prod.ext (π.injective e) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [two_mul]
  exact (incidence S p).trans (Nat.add_le_add (hr.trans (hm _)) (hc.trans (hm _)))

def window (p : Cell E) :=
  (univ.filter (Near src 2 p.2)).image (fun y => (p.1,y))

theorem in_window (p q : Cell E) : q ∈ window src p ↔ q.1 = p.1 ∧ Near src 2 p.2 q.2 := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨rfl,(mem_filter.mp hy).2⟩
  · rintro ⟨h,h'⟩
    exact mem_image.mpr ⟨q.2,mem_filter.mpr ⟨mem_univ _,h'⟩,Prod.ext h.symm rfl⟩

theorem window_symm {p q : Cell E} (h : q ∈ window src p) : p ∈ window src q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (in_window src p q).mp h
  exact (in_window src q p).mpr ⟨h₁.symm,h₂.symm,h₄,h₃⟩

theorem window_size (p : Cell E) : (window src p).card ≤ 5 :=
  card_image_le.trans (near_card src _)

theorem expand (S : Finset (Cell E)) : (S.biUnion (window src)).card ≤ S.card * 5 :=
  price 5 (D := S) (F := window src) (fun _ h => mem_biUnion.mp h)
    (fun a _ => window_size src a)

def safe (A : Finset (Cell E)) := cells src dst \ A.biUnion (window src)

theorem safe_of_mem {A : Finset (Cell E)} {a : Cell E} (h : a ∈ safe src dst A) :
    ∀ p ∈ window src a, p ∈ cells src dst ∧ p ∉ A := by
  intro p hp
  obtain ⟨ha,he⟩ := mem_sdiff.mp h
  obtain ⟨heq,hnear⟩ := (in_window src a p).mp hp
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun h' => he
    (mem_biUnion.mpr ⟨p,h',window_symm src hp⟩)⟩
  rw [heq,← hnear.1]
  exact (mem_filter.mp ha).2

theorem unsafe_count (A : Finset (Cell E)) (b : ℕ)
    (hr : ∀ i, (row A i).card ≤ b) (hc : ∀ j, (col A j).card ≤ b)
    (p : Cell E) : (singles (cells src dst \ safe src dst A) p).card ≤ 10*b := by
  let U := cells src dst \ safe src dst A
  have hu (q : Cell E) (hq : q ∈ U) : ∃ a ∈ A, q ∈ window src a := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    exact mem_biUnion.mp (by_contra fun he => h' (mem_sdiff.mpr ⟨h,he⟩))
  have h₁ : (row U p.1).card ≤ b*5 := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hr p.1))
    refine price 5 (F := window src) ?_ (fun a _ => window_size src a)
    intro q hq
    obtain ⟨h,he⟩ := mem_filter.mp hq
    obtain ⟨a,ha,hm⟩ := hu q h
    exact ⟨a,mem_filter.mpr ⟨ha,((in_window src a q).mp hm).1.symm.trans he⟩,hm⟩
  let F := fun j => (col A j).image (fun a => (a.1,p.2))
  have h₂ : (col U p.2).card ≤ 5*b := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (near_card src p.2))
    refine price b (F := F) ?_ (fun j _ => card_image_le.trans (hc j))
    intro q hq
    obtain ⟨h,he⟩ := mem_filter.mp hq
    obtain ⟨a,ha,hm⟩ := hu q h
    obtain ⟨h₃,h₄⟩ := (in_window src q a).mp (window_symm src hm)
    exact ⟨a.2,mem_filter.mpr ⟨mem_univ _,by rwa [← he]⟩,mem_image.mpr
      ⟨a,mem_filter.mpr ⟨ha,rfl⟩,Prod.ext h₃ he.symm⟩⟩
  apply (incidence U p).trans
  omega

end LinearCycles.Tour
end
