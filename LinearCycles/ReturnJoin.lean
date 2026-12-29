module

public import LinearCycles.ReturnCross

/-! All five bounds propagate through concatenation. A common polynomial factor absorbs the two visits and the two possible directions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

variable {P : Paths X K A} {Q : Paths X L B}
  {f : A → Counts} {g : B → Counts}

theorem Bounds.enlarge (h : Bounds P f M δ) (hδ : 0 ≤ δ) (hb : M ≤ b) : Bounds P f b δ :=
  let he := mul_le_mul_of_nonneg_right hb hδ
  ⟨h.seen.trans hb,fun u v => (h.wide u v).trans he,fun u => (h.front u).trans he,
    fun v => (h.back v).trans he,h.cost.trans he⟩

theorem Bounds.join (h : Bounds P f M δ) (k : Bounds Q g M δ) (hm : 1 ≤ M) (hδ : 0 ≤ δ) :
    Bounds (P.join Q) (fun z => (f z.2.1).add (g z.2.2)) (4*M^2) δ := by
  have h₀ : 0 ≤ M := zero_le_one.trans hm
  have ha : 0 ≤ M * δ := mul_nonneg h₀ hδ
  have hn : M ≤ M^2 := le_self_pow₀ hm (by decide)
  have hh := mul_le_mul_of_nonneg_right hn hδ
  constructor
  · refine (P.join_bill Q (f := Returns.seen f) (g := Returns.seen g)
      (fun z => (f z).seen_nn) (fun z => (g z).seen_nn)).trans ?_
    exact (add_le_add h.seen k.seen).trans (by linarith only [h₀,hn])
  · intro u v
    refine (add_entry P Q ha h.wide k.wide u v).trans ?_
    linarith only [ha,hh]
  · intro u
    change row ((P.join Q).measure (fun z =>
      Paths.added (Returns.front f) (Returns.front g) z + productCost (Returns.wide f) (Returns.seen g) z)) u ≤ _
    rw [row_add]
    refine (add_le_add (add_row P Q (f := Returns.front f) (g := Returns.front g) (fun z => (f z).front_nn)
      ha h.front k.front u) (h.extended_front k ha u)).trans ?_
    linarith only [ha,hh]
  · intro v
    change col ((P.join Q).measure (fun z =>
      Paths.added (Returns.back f) (Returns.back g) z + productCost (Returns.seen f) (Returns.wide g) z)) v ≤ _
    rw [col_add]
    refine (add_le_add (add_col P Q (f := Returns.back f) (g := Returns.back g) (fun z => (g z).back_nn)
      ha h.back k.back v) (h.extended_back k ha v)).trans ?_
    linarith only [ha,hh]
  change (P.join Q).bill (fun z => Paths.added (Returns.cost f) (Returns.cost g) z +
    productCost (Returns.back f) (Returns.seen g) z + productCost (Returns.seen f) (Returns.front g) z) ≤ _
  rw [bill_add,bill_add]
  have hc := (P.join_bill Q (f := Returns.cost f) (g := Returns.cost g)
    (fun z => (f z).cost_nn) (fun z => (g z).cost_nn)).trans (add_le_add h.cost k.cost)
  refine (add_le_add (add_le_add hc (h.left_cross k ha)) (h.right_cross k ha)).trans ?_
  linarith only [hh]

def Limited (s : Itinerary X K Y) (f : Y → Counts) (M δ : ℝ) :=
  Bounds s.paths (test s f) M δ

theorem Limited.append {s : Itinerary X K Y} {t : Itinerary X L Y} {p : Y → Counts}
    (h : Limited s p M δ) (k : Limited t p M δ) (hm : 1 ≤ M) (hδ : 0 ≤ δ) :
    Limited (s.append t) p (4*M^2) δ := by
  rw [Limited,show test (s.append t) p = _ from funext (test_append s t p)]
  exact Bounds.join h k hm hδ

end Returns
end LinearCycles.Sampling
end
