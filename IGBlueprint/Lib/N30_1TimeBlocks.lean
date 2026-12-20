import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Interval.Set.Infinite

/-! The closure of the times spent in one old face decomposes into
finitely many closed blocks once only finitely many contact times can
appear on its frontier. Isolated exceptional times are retained. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1TimeBlocks

/-- A closed subset of the unit interval has a finite gap decomposition
when its frontier is contained in a prescribed finite separator set. -/
theorem exists_gap_blocks {S E : Set ℝ} (hS : IsClosed S)
    (hSI : S ⊆ Icc 0 1) (hE : E.Finite) (hfr : frontier S ⊆ E) :
    let E' := insert (0 : ℝ) (insert 1 (E ∩ Icc 0 1))
    ∃ T : Set (ℝ × ℝ), T.Finite ∧
      (∀ q ∈ T, q.1 ∈ E' ∧ q.2 ∈ E' ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1 ∧
        Icc q.1 q.2 ⊆ S ∧ Disjoint (Ioo q.1 q.2) E') ∧
      S = ⋃ q ∈ T, Icc q.1 q.2 := by
  let S₀ := E
  let E := insert (0 : ℝ) (insert 1 (S₀ ∩ Icc 0 1))
  have hE : E.Finite := (hE.subset inter_subset_left).insert 1 |>.insert 0
  have hEI : E ⊆ Icc 0 1 := by
    intro x hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hx.2
  have hfrE : frontier S ⊆ E := fun x hx =>
    Or.inr (Or.inr ⟨hfr hx,hSI (hS.closure_eq ▸ frontier_subset_closure hx)⟩)
  let T := {q : ℝ × ℝ | q ∈ E ×ˢ E ∧ q.1 ≤ q.2 ∧ Icc q.1 q.2 ⊆ S ∧
    Disjoint (Ioo q.1 q.2) E}
  have hT : T.Finite := (hE.prod hE).subset fun q hq => hq.1
  refine ⟨T,hT,fun q hq => ⟨hq.1.1,hq.1.2,(hEI hq.1.1).1,hq.2.1,(hEI hq.1.2).2,hq.2.2.1,hq.2.2.2⟩,
    subset_antisymm ?_ (iUnion₂_subset fun q hq => hq.2.2.1)⟩
  intro x hx
  by_cases hxE : x ∈ E
  · refine mem_iUnion₂.2 ⟨(x,x),⟨⟨hxE,hxE⟩,le_rfl,?_,by rw [Ioo_self]; exact empty_disjoint _⟩,le_rfl,le_rfl⟩
    rw [Icc_self]
    exact singleton_subset_iff.2 hx
  have hxI := hSI hx
  have hx0 : 0 < x := lt_of_le_of_ne hxI.1 (fun h => hxE (Or.inl h.symm))
  have hx1 : x < 1 := lt_of_le_of_ne hxI.2 (fun h => hxE (Or.inr (Or.inl h)))
  let L := E ∩ Iic x
  let R := E ∩ Ici x
  have hL : L.Finite := hE.subset inter_subset_left
  have hR : R.Finite := hE.subset inter_subset_left
  obtain ⟨a,ha,hmax⟩ := hL.isCompact.exists_isMaxOn
    ⟨0,Or.inl rfl,hx0.le⟩ continuous_id.continuousOn
  obtain ⟨b,hb,hmin⟩ := hR.isCompact.exists_isMinOn
    ⟨1,Or.inr (Or.inl rfl),hx1.le⟩ continuous_id.continuousOn
  have hax : a < x := lt_of_le_of_ne ha.2 (fun h => hxE (h ▸ ha.1))
  have hxb : x < b := lt_of_le_of_ne hb.2 (fun h => hxE (h.symm ▸ hb.1))
  have hgapE : Disjoint (Ioo a b) E := disjoint_left.2 fun y hy hyE => by
    by_cases hyx : y ≤ x
    · exact hy.1.not_ge (hmax ⟨hyE,hyx⟩)
    · exact hy.2.not_ge (hmin ⟨hyE,le_of_not_ge hyx⟩)
  have hgap : Ioo a b ⊆ (frontier S)ᶜ := fun y hy hyfr => disjoint_left.1 hgapE hy (hfrE hyfr)
  rw [compl_frontier_eq_union_interior] at hgap
  have hxS : x ∈ interior S := by
    rw [← self_sdiff_frontier]
    exact ⟨hx,fun h => hxE (hfrE h)⟩
  have hdis : Disjoint (interior S) (interior Sᶜ) := disjoint_left.mpr
    fun _ h h' => (interior_subset h') (interior_subset h)
  have hInt : Ioo a b ⊆ interior S := isPreconnected_Ioo.subset_left_of_subset_union
    isOpen_interior isOpen_interior hdis hgap ⟨x,⟨hax,hxb⟩,hxS⟩
  have hBlock : Icc a b ⊆ S := by
    rw [← closure_Ioo (hax.trans hxb).ne]
    exact closure_minimal (hInt.trans interior_subset) hS
  exact mem_iUnion₂.2 ⟨(a,b),⟨⟨ha.1,hb.1⟩,(hax.trans hxb).le,hBlock,hgapE⟩,hax.le,hxb.le⟩

/-- A closed subset of the unit interval with finite frontier is a
finite union of closed intervals, with endpoints among the frontier
and the original endpoints. -/
theorem exists_finite_closed_blocks {S : Set ℝ} (hS : IsClosed S)
    (hSI : S ⊆ Icc 0 1) (hfr : (frontier S).Finite) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧
      (∀ q ∈ T, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1 ∧ Icc q.1 q.2 ⊆ S) ∧
      S = ⋃ q ∈ T, Icc q.1 q.2 := by
  obtain ⟨T,hT,hq,hcover⟩ := exists_gap_blocks hS hSI hfr subset_rfl
  exact ⟨T,hT,fun q h => ⟨(hq q h).2.2.1,(hq q h).2.2.2.1,(hq q h).2.2.2.2.1,
    (hq q h).2.2.2.2.2.1⟩,hcover⟩

/-- A regular contact time has either a neighborhood filled densely by
visits or a neighborhood with no visits. Thus boundary times of the
closure of the visit times lie in the given exceptional set. -/
theorem frontier_closure_subset_of_local_contacts {S E : Set ℝ}
    (hgood : ∀ t ∉ E, (∀ᶠ u in 𝓝 t, u ∈ closure S) ∨ ∀ᶠ u in 𝓝 t, u ∉ S) :
    frontier (closure S) ⊆ E := by
  intro t ht
  by_contra hn
  rcases hgood t hn with h | h
  · exact ht.2 (mem_interior_iff_mem_nhds.2 h)
  · exact (mem_closure_iff_frequently.1 (by simpa only [closure_closure] using frontier_subset_closure ht)) h

/-- Only finitely many physical exceptional values of an injective
compact traversal can contribute to its exceptional times. -/
theorem finite_exceptional_times {Y : Type*} {w : ℝ → Y} (hwi : InjOn w (Icc 0 1))
    {E : Set Y} (hE : E.Finite) : (Icc (0 : ℝ) 1 ∩ w ⁻¹' E).Finite :=
  (hE.subset (image_subset_iff.mpr inter_subset_right)).of_finite_image (hwi.mono inter_subset_left)

end IGBlueprint.Lib.N30_1TimeBlocks
