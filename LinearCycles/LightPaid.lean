module

public import LinearCycles.ChargeScope
public import LinearCycles.KeepTests

/-! The allocation bound on the remaining variables pays for all
failures and conflicts counted in the tour criterion. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable (C : Bool → ∀ e, Ω e → Prop)
  (y : (∀ e, Ω e) → Arc V → V)
  (s : (∀ e, Ω e) → Arc V → Arc V → Set V)
variable {x : ∀ e, Ω e} {a : TestId V → ℝ}

theorem light_paid {d : ℝ} (hd : 0 < d)
    (hg : Span X (6*r) W) (hw : LocalWalk y s X r) (hem : ∀ z e, s z e e = ∅)
    (hk : Kept R C (extent X r) Z W x a)
    (hl : Light (extent X r) (charge C y s X r Z W d) x a) :
    Paid X d (fun e : Active R => y x e.val) (fun e f => s x e.val f.val)
      (fun e => zone (extent X r) a e.val) (fun i => charge C y s X r Z W d i x) := by
  refine ⟨fun i => charge_pos C y s hd i x,fun e => hl _ (hk.load e),?_,?_⟩
  · intro e q he hq hf
    have h := hk.turn q hq hf.1
    have hf' : failed X (y x) (s x) (pair q) := ⟨h.1.2.2.2,hf.2⟩
    have hc := single_close hg h.1
    constructor
    · apply in_zone
      · rw [singleId,extent,ite_eq_left hc]
        exact pivot he
      rw [singleId,extent,ite_eq_left hc]
      exact hk.low q
    rw [singleId,charge,ite_eq_left hc,prices,ite_eq_left ⟨h,hf'⟩]
  intro e q p he hq hp
  obtain ⟨hp,h₁,h₂,h₃,h₄,v,ha,hb⟩ := mem_filter.mp hp
  have hv (u : Cell (Active R)) (h : v ∈ s x u.1.val u.2.val) : u.1 ≠ u.2 := by
    intro he
    rw [he,hem] at h
    exact h
  have h := hk.turn q hq (hv q ha)
  have h' := hk.turn p hp (hv p hb)
  have hm : meets (s x) (pair q) (pair p) :=
    ⟨fun h => h₁ (Subtype.ext h),fun h => h₂ (Subtype.ext h),
      fun h => h₃ (Subtype.ext h),fun h => h₄ (Subtype.ext h),v,ha,hb⟩
  have hc := double_close y s hw hm
  constructor
  · apply in_zone
    · change e.val ∈ extent X r (.inr (pair q,pair p))
      rw [extent,ite_eq_left hc]
      exact mem_union_left _ (pivot he)
    change ∀ k ∈ extent X r (.inr (pair q,pair p)), _
    rw [extent,ite_eq_left hc]
    intro k hk'
    exact (mem_union.mp hk').elim (hk.low q k) (hk.low p k)
  change 10^12/d^2 ≤ charge C y s X r Z W d (.inr (pair q,pair p)) x
  rw [charge,ite_eq_left hc,prices,ite_eq_left ⟨h,h',hm⟩]

end LinearCycles.Tests
end
