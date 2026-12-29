module

public import LinearCycles.ManyMatchings

/-! Independent choices of matching indices at distinct centers still yield a permutation. A given pair of arcs can occur at only one index. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable {V : Type} {src dst : E → V} {A B T : Finset E} {O F : Finset (Cell E)}
  {K : ℝ} {b : Bool} {v : V}
variable {q : Cell E} [Fintype E] (p : Pack T O k)
variable (ho : O ⊆ cells src dst)

include ho in
theorem Pack.compatible (i : Fin k) (x : T) :
    src (p.perm i x).val = dst x.val :=
  (mem_filter.mp (ho (p.allowed i x))).2

def Pack.assign (dst : E → V) (d : V → Fin k) (x : T) :=
  p.perm (d (dst x.val)) x

include ho in
theorem Pack.assign_inj (d : V → Fin k) : Function.Injective (p.assign dst d) := by
  intro x y h
  have hh : dst x.val = dst y.val :=
    (p.compatible ho _ x).symm.trans
      ((congrArg (fun z : T => src z.val) h).trans (p.compatible ho _ y))
  unfold assign at h
  rw [hh] at h
  exact (p.perm _).injective h

def Pack.blend (ho : O ⊆ cells src dst) (d : V → Fin k) : Equiv.Perm ↥T :=
  Equiv.ofBijective (p.assign dst d) (p.assign_inj ho d).bijective_of_finite

theorem Pack.blend_uses (d : V → Fin k) : Uses O T (p.blend ho d) :=
  fun x => p.allowed (d (dst x.val)) x

omit [Fintype E] in
theorem Pack.unique {i j : Fin k} (h : q ∈ played T (p.perm i))
    (h' : q ∈ played T (p.perm j)) : i = j := by
  obtain ⟨x,rfl⟩ := mem_played.mp h
  obtain ⟨y,he⟩ := mem_played.mp h'
  have hy : y = x := Subtype.ext (Prod.mk.inj he).1
  subst y
  exact p.distinct x (Subtype.ext (Prod.mk.inj he).2.symm)

theorem Pack.chosen_iff (d : V → Fin k) :
    q ∈ played T (p.blend ho d) ↔ q ∈ played T (p.perm (d (dst q.1))) := by
  rw [mem_played,mem_played]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  rintro ⟨x,hx⟩
  have he : x.val = q.1 := congrArg Prod.fst hx
  rw [← he] at hx
  exact ⟨x,hx⟩

end LinearCycles.Cascade
end
