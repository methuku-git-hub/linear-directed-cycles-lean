module

public import LinearCycles.BestExterior

/-! Remove whole classes successively without renormalizing. The result records a disjoint collection of positive classes and the total mass left out. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Extraction
open Finset Real
open scoped Classical

variable {Ω I E : Type} {p : Ω → ℝ} {U A D : Finset Ω}
variable {d : I → Ω → E} {r : I → E → ℝ} {w : I → ℝ} {L : Finset I}
variable {i j : I} {x : Ω} {e : E} {B C η : ℝ}

structure Good (p : Ω → ℝ) (d : I → Ω → E) (r : I → E → ℝ)
    (w : I → ℝ) (L : Finset I) (T η : ℝ) (j : I) (D : Finset Ω) : Prop where
  index : j ∈ L
  pos : 0 < mass p D
  short : η * exp (w j) < T
  same : ∀ x ∈ D, ∀ y ∈ D, d j x = d j y
  rate : ∀ x ∈ D, 0 < r j (d j x)
  compare : ∀ k ∈ L, ∀ x ∈ D,
    mass p (fiber D d k (d k x)) * r j (d j x) ≤
      mass p D * r k (d k x) * exp (w k - w j)

structure Family (p : Ω → ℝ) (A : Finset Ω) (d : I → Ω → E) (r : I → E → ℝ)
    (w : I → ℝ) (L : Finset I) (T η : ℝ) (S : Finset (I × Finset Ω)) : Prop where
  blocks : ∀ z ∈ S, z.2 ⊆ A ∧ Good p d r w L T η z.1 z.2
  disjoint : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → Disjoint z.2 y.2
  total : mass p A ≤ η + ∑ z ∈ S, mass p z.2

theorem Peak.good (m : Peak p A d r w L j e)
    (h : Scheme p U d r L i B C) (ha : A ⊆ U) (hs : η < mass p A) :
    Good p d r w L (B*exp (w i)*C) η j (fiber A d j e) := by
  refine ⟨m.index,fiber_pos h.pos ha m.occurs,m.short h ha hs,?_,?_,?_⟩
  · exact fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro x hx
    rw [(mem_filter.mp hx).2]
    exact h.rate m.index (image_mono _ ha m.occurs)
  intro k hk x hx
  rw [(mem_filter.mp hx).2]
  exact m.compare h ha hk (mem_image_of_mem _ (mem_filter.mp hx).1)

theorem Family.add {T : ℝ} {S : Finset (I × Finset Ω)}
    (hf : Family p (A \ D) d r w L T η S) (hd : D ⊆ A)
    (hg : Good p d r w L T η j D) :
    Family p A d r w L T η (insert (j,D) S) := by
  have hh (z) (hz : z ∈ S) : Disjoint D z.2 :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hf.blocks z hz).1 hy)).2 hx
  have hn : (j,D) ∉ S := by
    intro h
    have he : D = ∅ := disjoint_self.mp (hh (j,D) h)
    have hp := hg.pos
    simp [he,mass] at hp
  constructor
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨hd,hg⟩
    exact ⟨(hf.blocks z hz).1.trans sdiff_subset,(hf.blocks z hz).2⟩
  · intro z hz y hy hne
    rcases mem_insert.mp hz with rfl|hz <;> rcases mem_insert.mp hy with rfl|hy
    · contradiction
    · exact hh y hy
    · exact (hh z hz).symm
    exact hf.disjoint z hz y hy hne
  rw [sum_insert hn]
  have he : mass p (A \ D) + mass p D = mass p A := sum_sdiff hd
  change mass p A ≤ η + (mass p D + _)
  linarith only [he,hf.total]

theorem Scheme.extract (h : Scheme p U d r L i B C) (w : I → ℝ) (hη : 0 ≤ η)
    (ha : A ⊆ U) :
    ∃ S, Family p A d r w L (B*exp (w i)*C) η S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hs : mass p A ≤ η
    · exact ⟨∅,by constructor <;> simp [hs]⟩
    have hn : A.Nonempty := by
      by_contra! h₀
      simp [h₀,mass,hη] at hs
    obtain ⟨j,e,m⟩ := peak_exists p d r w h.start hn
    let D := fiber A d j e
    have hd : D ⊆ A := filter_subset _ _
    have he : A \ D ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      intro hh
      obtain ⟨x,hx,hf⟩ := mem_image.mp m.occurs
      have hx' : x ∈ A \ D := by rw [hh]; exact hx
      exact (mem_sdiff.mp hx').2 (mem_filter.mpr ⟨hx,hf⟩)
    obtain ⟨S,hS⟩ := ih _ he (sdiff_subset.trans ha)
    exact ⟨_,hS.add hd (m.good h ha (lt_of_not_ge hs))⟩

end LinearCycles.Extraction
end
