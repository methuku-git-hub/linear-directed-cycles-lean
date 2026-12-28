module

public import LinearCycles.ColorCount

/-! A nonzero iterated count has a witness obtained by successive
flags. Restrictions on the labels can be checked just on those flags. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

inductive Mesh (z : List A → A) : ℕ → List A → List A → Prop where
  | refl (l) : Mesh z 0 l l
  | step {n : ℕ} {l s t} : Flag z l s → Mesh z n s t → Mesh z (n+1) l t

variable {z : List A → A} {l t : List A} {n : ℕ}

theorem Mesh.length (h : Mesh z n l t) : t.length = l.length := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact ih.trans hs.length

theorem Mesh.all {P : A → Prop} (h : Mesh z n l t) (hp : ∀ a ∈ l, P a)
    (hz : ∀ s : List A, s ≠ [] → (∀ a ∈ s, P a) → P (z s)) : ∀ a ∈ t, P a := by
  induction h with
  | refl => exact hp
  | step hs _ ih =>
    apply ih
    intro a ha
    obtain ⟨s,hsub,hn,rfl⟩ := hs.member ha
    exact hz s hn fun a ha => hp a (hsub.subset ha)

theorem mesh_witness {f : Test A} (h : (divide z)^[n] f l ≠ 0) :
    ∃ t, Mesh z n l t ∧ f t ≠ 0 := by
  induction n generalizing l with
  | zero => exact ⟨l,.refl _,h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',divide] at h
    obtain ⟨s,hs,hf⟩ := fill_witness h rfl
    obtain ⟨t,ht,hh⟩ := ih hf
    exact ⟨t,.step hs ht,hh⟩

theorem mesh_add (z : List A → A) (n : ℕ) (f g : Test A) :
    (divide z)^[n] (f+g) = (divide z)^[n] f + (divide z)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext l
    exact congrFun (fill_add z _ _ _) l

theorem mesh_congr {f g : Test A} (h : ∀ t, Mesh z n l t → f t = g t) :
    (divide z)^[n] f l = (divide z)^[n] g l := by
  apply add_left_cancel (a := (divide z)^[n] f l)
  rw [cancel₂,← Pi.add_apply,← mesh_add]
  symm
  by_contra he
  obtain ⟨t,ht,hf⟩ := mesh_witness he
  rw [Pi.add_apply,h t ht,cancel₂] at hf
  exact hf rfl

def Sperner (c : A → I) (v : I → A) (z : List A → A) :=
  ∀ (n : ℕ) (S : List I) (t : List A), Mesh z n (S.map v) t → ∀ a ∈ t, c a ∈ S

theorem Sperner.zero {c : A → I} {v : I → A} (h : Sperner c v z)
    (n : ℕ) {S : Finset I} {T : List I} {i : I} (hi : i ∈ S) (ht : i ∉ T) :
    (divide z)^[n] (matchSet c S) (T.map v) = 0 := by
  by_contra he
  obtain ⟨t,ht',hh⟩ := mesh_witness he
  obtain ⟨a,ha,rfl⟩ := match_support c hh i hi
  exact ht (h n T t ht' a ha)

end LinearCycles.Subdivision
end
