module

public import LinearCycles.Parents

/-! Peel the last face in lexicographic order, retaining an initial
segment of the selected faces. -/

public section
namespace LinearCycles.Honeycomb.Face
variable {m k : ℕ} [NeZero m]

omit [NeZero m] in
theorem root_min {z : Cell m} (h : Root z) (w : Cell m) : key z ≤ key w := by
  obtain ⟨hx,hs⟩ := h
  rw [key,key,Prod.Lex.toLex_le_toLex]
  simp [hx,hs]
  omega

theorem subtree (hm : 3 ≤ m) (hk : m = 2*k+1) (S : Finset (Cell m))
    (ht : S ⊆ tree m) (hn : S.Nonempty)
    (init : ∀ z ∈ S, ∀ w ∈ tree m, key w < key z → w ∈ S) :
    ∃ l, boundary S l := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image S key hn
    by_cases he : S = {z}
    · rw [he]
      exact one_face hm z
    have hne : (S.erase z).Nonempty := by
      by_contra h
      apply he
      ext w
      constructor
      · intro hw
        apply Finset.mem_singleton.mpr
        by_contra h'
        exact h ⟨w,Finset.mem_erase.mpr ⟨h',hw⟩⟩
      · intro hw
        rwa [Finset.mem_singleton.mp hw]
    have hlt : ∀ w ∈ S.erase z, key w < key z := by
      intro w hw
      obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
      exact lt_of_le_of_ne (hmax w hw) ((key_inj hk).ne hne)
    have nr : ¬ Root z := by
      intro hr
      obtain ⟨w,hw⟩ := hne
      exact (hlt w hw).not_ge (root_min hr w)
    let u := parent m (col z) (tone z)
    have hu : adj z u ∈ S.erase z := by
      obtain ⟨hst,ha⟩ := (parent_iff hm hk (ht hz) nr u).mpr rfl
      exact Finset.mem_erase.mpr ⟨ne_of_apply_ne key ha.ne,init z hz _ hst ha⟩
    have uniq : ∀ v, adj z v ∈ S.erase z → v = u := by
      intro v hv
      exact (parent_iff hm hk (ht hz) nr v).mp
        ⟨ht (Finset.mem_of_mem_erase hv),hlt _ hv⟩
    obtain ⟨l,hl⟩ := ih (S.erase z) (Finset.erase_ssubset hz)
      ((Finset.erase_subset _ _).trans ht) hne (by
        intro a ha b hb hba
        exact Finset.mem_erase.mpr ⟨ne_of_apply_ne key (hba.trans (hlt a ha)).ne,
          init a (Finset.mem_of_mem_erase ha) b hb hba⟩)
    rw [← Finset.insert_erase hz]
    exact grow hm (Finset.notMem_erase _ _) hu uniq hl

theorem odd_boundary (hm : 3 ≤ m) (ho : Odd m) :
    ∃ (l : List (Vertex m)) (a : Node m), route a l a ∧ (l.map Prod.fst).Nodup ∧
      2*m^2 ≤ l.length ∧ 6 ≤ totalTurn l := by
  obtain ⟨k,hk⟩ := ho
  have hc := tree_size hk
  have hn : (tree m).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l,⟨a,ha⟩,hd,hl,ht,_⟩ := subtree hm hk (tree m) (Finset.Subset.refl _) hn
    (fun _ _ _ h _ => h)
  refine ⟨l,a,ha,hd,?_,ht⟩
  rw [hl]
  nlinarith [congrArg (fun j => j^2) hk]

end LinearCycles.Honeycomb.Face
