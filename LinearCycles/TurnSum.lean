module

public import LinearCycles.Cheap

/-! Reindex all legal turns by triples of centers, and the turns
through an arc by the single opposite center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {f g : Turn V → ℝ}

omit [Fintype V] in
theorem restrict_cost {α : Type} (M : Finset (Turn V)) (I : Finset α) (a : α → Turn V)
    (hi : Function.Injective a) (h : ∀ q ∈ M, Legal Z W q → q ∈ I.image a)
    (hg : ∀ q, 0 ≤ g q) (hb : ∀ q, f q ≤ g q) (h₀ : ∀ q, ¬Legal Z W q → f q = 0) :
    ∑ q ∈ M, f q ≤ ∑ i ∈ I, g (a i) := by
  rw [← sum_image hi.injOn,← sum_filter_of_ne (p := Legal Z W) (s := M) (f := f)
    (fun q _ hq => by_contra fun hn => hq (h₀ q hn))]
  exact (sum_le_sum (fun q _ => hb q)).trans (sum_le_sum_of_subset_of_nonneg
    (fun q hq => h q (mem_filter.mp hq).1 (mem_filter.mp hq).2) (fun q _ _ => hg q))

theorem inc_cost (e : Arc V) (hf : ∀ q, 0 ≤ f q) (hg : ∀ q, 0 ≤ g q)
    (hb : ∀ q, f q ≤ g q) (h₀ : ∀ q, ¬Legal Z W q → f q = 0) :
    inc e f ≤ (∑ k ∈ Z, g (e,(e.2,k))) + (∑ i ∈ Z, g ((i,e.1),e)) := by
  let A := univ.filter fun q : Turn V => e = q.1
  let B := univ.filter fun q : Turn V => e = q.2
  have he : (univ.filter fun q => e ∈ ends q) = A ∪ B := by ext q; simp [A,B,ends_pair]
  rw [inc,he]
  have h : ∑ q ∈ A ∪ B, f q ≤ (∑ q ∈ A, f q) + ∑ q ∈ B, f q := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => hf q)
  refine h.trans (add_le_add ?_ ?_)
  · refine restrict_cost A Z (fun k => (e,(e.2,k))) (fun _ _ h => congrArg (fun q => q.2.2) h)
      ?_ hg hb h₀
    rintro ⟨⟨i,j⟩,⟨u,v⟩⟩ h hl
    have hx := (mem_filter.mp h).2
    exact mem_image.mpr ⟨v,((mem_arcs _).mp hl.2.1).1.2,by
      change e = (i,j) at hx
      have hu : u = j := hl.2.2.1
      rw [hx,hu]⟩
  refine restrict_cost B Z (fun i => ((i,e.1),e)) (fun _ _ h => congrArg (fun q => q.1.1) h)
    ?_ hg hb h₀
  rintro ⟨⟨i,j⟩,⟨u,v⟩⟩ h hl
  have hx : e = (u,v) := (mem_filter.mp h).2
  have hu : u = j := hl.2.2.1
  exact mem_image.mpr ⟨i,((mem_arcs _).mp hl.1).1.1,by rw [hx,hu]⟩

theorem all_cost (hg : ∀ q, 0 ≤ g q) (hb : ∀ q, f q ≤ g q)
    (h₀ : ∀ q, ¬Legal Z W q → f q = 0) :
    ∑ q, f q ≤ ∑ j ∈ Z, ∑ i ∈ Z, ∑ k ∈ Z, g ((i,j),(j,k)) := by
  let a (u : V × V × V) : Turn V := ((u.2.1,u.1),(u.1,u.2.2))
  have hi : Function.Injective a :=
    fun _ _ h => congrArg (fun q : Turn V => (q.1.2,q.1.1,q.2.2)) h
  have hh := restrict_cost univ (Z ×ˢ (Z ×ˢ Z)) a hi (Z := Z) (W := W) ?_ hg hb h₀
  · simpa only [sum_product,a] using hh
  rintro ⟨⟨i,j⟩,⟨u,v⟩⟩ _ hl
  obtain ⟨⟨hi,hj⟩,_⟩ := (mem_arcs _).mp hl.1
  have hu : u = j := hl.2.2.1
  exact mem_image.mpr ⟨(j,i,v),mem_product.mpr ⟨hj,mem_product.mpr
    ⟨hi,((mem_arcs _).mp hl.2.1).1.2⟩⟩,by rw [hu]⟩

end LinearCycles.Tests
end
