module

public import LinearCycles.Honeycomb

/-! The two symmetries at the origin suffice. Their subgroup is transitive
by propagation along directed walks. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb
variable {m : ℕ}

def symmetry (f : Equiv.Perm (Vertex m)) (h : ∀ a, f (turn a) = turn (f a))
    (k : ∀ a, f (cross a) = cross (f a)) : automorphismGroup (graph m) :=
  ⟨f,fun a b => by
    unfold graph
    rw [← h, ← k,f.injective.eq_iff,f.injective.eq_iff]⟩

def flip : automorphismGroup (graph m) :=
  let f : Vertex m → Vertex m := fun x => ((!x.1.1,-x.1.2),x.2)
  have h : Function.Involutive f := by
    rintro ⟨⟨b,z⟩,i⟩
    simp [f]
  symmetry ⟨f,f,h,h⟩ (fun _ => rfl) (by
    rintro ⟨⟨b,z⟩,i⟩
    change f (cross ((b,z),i)) = cross (f ((b,z),i))
    cases b <;> simp [f,cross,across] <;> abel)

def mat (z : Cell m) : Cell m := (-z.1-z.2,z.1)
def matInv (z : Cell m) : Cell m := (z.2,-z.1-z.2)
theorem mat_add (a b : Cell m) : mat (a+b) = mat a + mat b := by
  ext <;> simp [mat]
  abel
theorem mat_sub (a b : Cell m) : mat (a-b) = mat a - mat b := by
  ext <;> simp [mat]
  abel

theorem mat_step (i : Fin 3) : mat (d m i) + d m 1 = d m (i+1) := by
  fin_cases i <;> ext <;> simp [mat,d]

def rot (m : ℕ) : Equiv.Perm (Vertex m) where
  toFun x := ((x.1.1,mat x.1.2 + (if x.1.1 then d m 1 else 0)),x.2+1)
  invFun x := ((x.1.1,matInv (x.1.2 - (if x.1.1 then d m 1 else 0))),x.2-1)
  left_inv := by
    rintro ⟨⟨b,z⟩,i⟩
    simp [matInv,mat]
  right_inv := by
    rintro ⟨⟨b,z⟩,i⟩
    have h : ∀ t : Cell m, mat (matInv t) = t := by
      intro t
      ext <;> simp [matInv,mat]
      abel
    simp [h]

def rotate : automorphismGroup (graph m) :=
  symmetry (rot m) (fun _ => rfl) (by
    rintro ⟨⟨b,z⟩,i⟩
    cases b <;> simp [rot,cross,across,mat_add,mat_sub,← mat_step i]
    abel)

theorem transitive [NeZero m] : VertexTransitive (graph m) := by
  let e : Vertex m := A 0 0
  let G := automorphismGroup (graph m)
  have local_move : ∀ y, graph m e y → ∃ g : G, g.val e = y := by
    rintro y (rfl|rfl)
    · exact ⟨rotate,by simp [rotate,symmetry,rot,e,A,turn,mat]⟩
    · exact ⟨flip,by
        change ((true,-(0:Cell m)),(0:Fin 3)) = cross (A 0 0)
        simp [A,cross,across,d]⟩
  have orbit : ∀ z, ∃ g : G, g.val e = z := by
    intro z
    have hz : Reachable (graph m) e z := from_zero z
    induction hz with
    | refl => exact ⟨1,rfl⟩
    | @tail u v _ ha ih =>
      obtain ⟨g,rfl⟩ := ih
      have he : graph m e (g.val.symm v) := (g.property _ _).mp (by simpa using ha)
      obtain ⟨f,hf⟩ := local_move _ he
      refine ⟨g*f,?_⟩
      change g.val (f.val e) = v
      rw [hf,Equiv.apply_symm_apply]
  intro x y
  obtain ⟨g,rfl⟩ := orbit x
  obtain ⟨f,rfl⟩ := orbit y
  exact ⟨⟨(f*g⁻¹).val,(f*g⁻¹).property⟩, show f.val (g.val.symm (g.val e)) = f.val e by simp⟩

theorem cayley [NeZero m] : TwoGenerator (graph m) :=
  two_generator_of_arcs (A 0 0) loopless transitive connected turn cross
    (fun _ _ => Iff.rfl) turn_no_back cross_back

end LinearCycles.Honeycomb
