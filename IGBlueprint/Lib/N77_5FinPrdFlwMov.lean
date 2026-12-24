import IGBlueprint.Lib.N77_5FinPrdFlwSpl
import IGBlueprint.Lib.N77_5FinPrdFlwLen
import IGBlueprint.Lib.N77_2FinNeg

/-!
# 77.5, the law given the first path: the pockets do not depend on the first path (`MoveStep`)

A lens is a component of the complement of the path. If its boundary is on one stub, the rest of any other path with these stubs is
connected, reaches an end point and does not cross that boundary. So the lens is a component for the other path too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin

/-- A connected set which meets an open set and misses its boundary lies in it. -/
theorem stay {Z : Type} [TopologicalSpace Z] {S V : Set Z} (hS : IsPreconnected S) (hV : IsOpen V) (hm : (S ∩ V).Nonempty)
    (hf : Disjoint S (frontier V)) : S ⊆ V := by
  refine hS.subset_left_of_subset_union hV isClosed_closure.isOpen_compl (disjoint_left.2 fun z h1 h2 => h2 (subset_closure h1)) ?_ hm
  intro z hz
  by_cases h : z ∈ closure V
  · left; by_contra h1
    exact disjoint_left.1 hf hz (by rw [hV.frontier_eq]; exact ⟨h, h1⟩)
  · exact .inr h

/-- The complement of the path, read in the plane. -/
theorem slit_iff {a : Passage} {X : Curve} (h : a.lifts X) (z : ℂ) : z ∈ Slit a.pos ↔ pt z ∉ X.trace := by
  have h0 := N77_5Tips.properLine_of_line h.1
  refine not_congr ⟨?_, fun hz => ?_⟩
  · rintro (rfl | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · rw [← (N77_2Fin.proper_of_lift h).1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · obtain ⟨t, ht, e⟩ := N34_3.logit_surj s
      rw [← N34_3.expPacked_packed_gap]
      refine show_trace h ?_
      rw [N34_3.packedLine_eq h0, N4_7Dim.trace_ofRaw]
      exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, by rw [N34_3.lineRaw_apply, N34_3.lineFun_mid a ht, e]⟩
  · by_cases h1 : z = 0
    · exact .inl h1
    · obtain ⟨s, hs⟩ := N77_5Tips.mem_trace_lift h0 h.2 h1 hz
      exact .inr ⟨_, ⟨s, rfl⟩, hs⟩

/-- The lens is a component of the complement of the path. -/
theorem phys_comp {a b : Passage} {X Y : Curve} (h : orderedLifts a b (X, Y)) {l : Lens} (hl : l.incident a (a.translate 1)) :
    IsComp (Slit a.pos) l.physical := by
  have hc := N77_2Fin.core_of_ordered h
  exact exp_comp hc.lf (N77_1Fin.Lin.below hc) hl.2.1

theorem slit_open {a : Passage} {X : Curve} (h : a.lifts X) : IsOpen (Slit a.pos) := by
  have : Slit a.pos = pt ⁻¹' X.traceᶜ := by ext z; exact slit_iff h z
  rw [this]
  exact (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed.isOpen_compl.preimage OnePoint.continuous_coe

/-- The case of one stub. -/
theorem move_one {a b a' b' : Passage} {X Y X' Y' : Curve} (h : orderedLifts a b (X, Y)) (h' : orderedLifts a' b' (X', Y')) {l : Lens}
    (hl : l.incident a (a.translate 1)) {S R : Set Sph} (hS : S ⊆ X.trace) (hf : frontier (pt '' l.physical) ⊆ S) (hX : X'.trace = S ∪ R)
    (hR : IsPreconnected R) (hRS : Disjoint R S) {e : Sph} (he : e ∈ R) (he' : e ∈ X.trace) : IsComp (Slit a'.pos) l.physical := by
  obtain ⟨v, hv, hV⟩ := phys_comp h hl
  have ho : IsOpen (pt '' l.physical) := by
    rw [hV]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (slit_open h.1).connectedComponentIn
  have hoff : ∀ z ∈ l.physical, pt z ∉ X.trace := fun z hz => (slit_iff h.1 z).1 (by rw [hV] at hz; exact connectedComponentIn_subset _ _ hz)
  have hv0 : v ∈ l.physical := hV ▸ mem_connectedComponentIn hv
  have hRV : Disjoint R (pt '' l.physical) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨z, hz, ez⟩ := stay hR ho hne (hRS.mono_right hf) he
    exact hoff z hz (ez ▸ he')
  have hsub : l.physical ⊆ Slit a'.pos := by
    intro z hz
    rw [slit_iff h'.1, hX]
    rintro (h1 | h1)
    · exact hoff z hz (hS h1)
    · exact disjoint_left.1 hRV h1 ⟨z, hz, rfl⟩
  refine ⟨v, hsub hv0, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rw [hV] at hsub ⊢
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hv) hsub
  · have h1 : IsPreconnected (pt '' connectedComponentIn (Slit a'.pos) v) :=
      isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
    have h2 := stay h1 ho ⟨pt v, ⟨v, mem_connectedComponentIn (hsub hv0), rfl⟩, ⟨v, hv0, rfl⟩⟩ ?_
    · intro z hz
      obtain ⟨y, hy, e⟩ := h2 ⟨z, hz, rfl⟩
      rwa [← OnePoint.coe_injective e]
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ h3
      exact (slit_iff h'.1 z).1 (connectedComponentIn_subset _ _ hz) (hX ▸ .inl (hf h3))

/-- A component of the complement is a lens, with a scaled chart. -/
theorem lens_of_phys {a b : Passage} {X Y : Curve} (h : orderedLifts a b (X, Y)) {V : Set ℂ} (hV : IsComp (Slit a.pos) V) :
    ∃ l : Lens, (l.incident a (a.translate 1) ∧ l.scaled) ∧ l.physical = V := by
  have hc := N77_2Fin.core_of_ordered h
  obtain ⟨v, hv, hV⟩ := hV
  obtain ⟨w, hw, rfl⟩ := (bijOn_gap hc.lf (N77_1Fin.Lin.below hc)).surjOn hv
  obtain ⟨l, hl, hd⟩ := (N77_1Fin.clauses h).1 _ ⟨w, hw, rfl⟩
  refine ⟨l, hl, ?_⟩
  obtain ⟨v', hv', hV'⟩ := phys_comp h hl.1
  have hm : Complex.exp w ∈ l.physical := mem_image_of_mem _ (hd ▸ mem_connectedComponentIn hw)
  rw [hV]
  rw [hV'] at hm ⊢
  exact connectedComponentIn_eq hm

/-- **3. Move.** -/
theorem moveStep : MoveStep := by
  intro A D X X' l hd hh hh' hl hp
  obtain ⟨-, j, Y, hk⟩ := id hh
  obtain ⟨-, j', Y', hk'⟩ := id hh'
  have ho := hk.2.2.2.2.2.2.2
  have ho' := hk'.2.2.2.2.2.2.2
  have p := N77_2Fin.proper_of_lift ho.1
  have p' := N77_2Fin.proper_of_lift ho'.1
  refine lens_of_phys ho' ?_
  rcases hp with hp | hp
  · obtain ⟨R, h1, h2, h3, h4⟩ := hh'.inner hd
    obtain ⟨R₀, g1, -⟩ := hh.inner hd
    refine move_one ho ho' hl (g1 ▸ subset_union_left) hp h1 h2 h3 h4 ?_
    have : X'.finish = X.finish := p'.2.1.trans p.2.1.symm
    rw [this]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · obtain ⟨R, h1, h2, h3, h4⟩ := hh'.outer hd
    obtain ⟨R₀, g1, -⟩ := hh.outer hd
    refine move_one ho ho' hl (g1 ▸ subset_union_left) hp h1 h2 h3 h4 ?_
    have : X'.start = X.start := p'.1.trans p.1.symm
    rw [this]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

end IGBlueprint.Lib.N77_5FinPrd.Flw
