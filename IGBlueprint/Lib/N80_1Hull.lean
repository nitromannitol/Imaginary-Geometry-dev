import IGBlueprint.Lib.N19_2Geo

/-! # 80.1: the filled hull of a stub, read in the plane -/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N80Hull

theorem isPreconnected_trace (c : Curve) : IsPreconnected c.trace := by
  haveI : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  rw [IGBlueprint.Lib.N19_2.trace_eq_range]; exact isPreconnected_range c.rep.continuous

theorem nonempty_trace (c : Curve) : c.trace.Nonempty := by
  rw [IGBlueprint.Lib.N19_2.trace_eq_range]; exact ⟨_, mem_range_self 0⟩

/-- The component of the sphere complement of a compact plane set that contains `pole` is, in the plane,
a component of the plane complement. -/
theorem preimage_unbounded {X : Set ℂ} (hX : IsCompact X) :
    ∃ p : ℂ, pt ⁻¹' connectedComponentIn (pt '' X)ᶜ pole = connectedComponentIn Xᶜ p := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ X ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall 0
    exact ⟨max R 1, lt_max_of_lt_right one_pos, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  set E : Set ℂ := (Metric.closedBall 0 R)ᶜ with hEdef
  have hEp : IsPreconnected E := by
    have h : E = Complex.exp '' {w : ℂ | Real.log R < w.re} := by
      ext z
      constructor
      · intro hz
        have hz' : R < ‖z‖ := by simpa [hEdef] using hz
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hR0.trans hz')
        refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
        show Real.log R < (Complex.log z).re
        rw [Complex.log_re]; exact Real.log_lt_log hR0 hz'
      · rintro ⟨w, hw, rfl⟩
        have h2 : R < ‖Complex.exp w‖ := by
          rw [Complex.norm_exp, ← Real.exp_log hR0]; exact Real.exp_lt_exp.2 hw
        simpa [hEdef] using h2
    rw [h]
    exact (convex_halfSpace_re_gt _).isPreconnected.image _ Complex.continuous_exp.continuousOn
  have hEX : E ⊆ Xᶜ := compl_subset_compl.2 hR
  set p : ℂ := ((R + 1 : ℝ) : ℂ) with hp
  have hpE : p ∈ E := by
    show p ∉ Metric.closedBall 0 R
    rw [mem_closedBall_zero_iff, hp, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  set D := connectedComponentIn Xᶜ p with hD
  have hED : E ⊆ D := hEp.subset_connectedComponentIn hpE hEX
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hemb : Topology.IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have hpole : pole ∈ (pt '' X)ᶜ := by rintro ⟨x, -, h⟩; exact OnePoint.coe_ne_infty x h
  refine ⟨p, Subset.antisymm ?_ ?_⟩
  · intro w hw
    by_contra hwD
    have hwX : w ∈ Xᶜ := fun h => connectedComponentIn_subset _ _ hw ⟨w, h, rfl⟩
    set O := connectedComponentIn Xᶜ w with hO
    have hOo : IsOpen O := hX.isClosed.isOpen_compl.connectedComponentIn
    have hwO : w ∈ O := mem_connectedComponentIn hwX
    have hOR : O ⊆ Metric.closedBall 0 R := fun v hv => by
      by_contra h
      have h1 : O = connectedComponentIn Xᶜ v := connectedComponentIn_eq hv
      have h2 : D = connectedComponentIn Xᶜ v := connectedComponentIn_eq (hED h)
      have h3 : D = O := h2.trans h1.symm
      exact hwD (show w ∈ D by rw [h3]; exact hwO)
    have hOc : IsCompact (closure O) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hOR Metric.isClosed_closedBall)
    have hclO : closure O ∩ Xᶜ ⊆ O := by
      have h1 : IsPreconnected (closure O ∩ Xᶜ) := isPreconnected_connectedComponentIn.subset_closure
        (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
      exact h1.subset_connectedComponentIn ⟨subset_closure hwO, hwX⟩ inter_subset_right
    have hu : IsOpen (pt '' O) := hemb.isOpenMap _ hOo
    have hv : IsOpen (pt '' closure O)ᶜ := (hOc.image hpt).isClosed.isOpen_compl
    have huv : Disjoint (pt '' O) (pt '' closure O)ᶜ :=
      disjoint_compl_right.mono_left (image_mono subset_closure)
    have hsub : connectedComponentIn (pt '' X)ᶜ pole ⊆ pt '' O ∪ (pt '' closure O)ᶜ := by
      intro y hy
      by_cases h : y ∈ pt '' closure O
      · obtain ⟨v, hv1, rfl⟩ := h
        exact Or.inl ⟨v, hclO ⟨hv1, fun h => connectedComponentIn_subset _ _ hy ⟨v, h, rfl⟩⟩, rfl⟩
      · exact Or.inr h
    have h3 := (isPreconnected_connectedComponentIn (x := pole) (F := (pt '' X)ᶜ)).subset_left_of_subset_union
      hu hv huv hsub ⟨pt w, hw, w, hwO, rfl⟩
    obtain ⟨v, -, h4⟩ := h3 (mem_connectedComponentIn hpole)
    exact OnePoint.coe_ne_infty v h4
  · have h1 : IsPreconnected (insert pole (pt '' D)) := by
      refine (isPreconnected_connectedComponentIn.image _ hpt.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
      refine mem_closure_of_tendsto (b := Filter.cocompact ℂ) (f := pt) ?_ ?_
      · rw [← Filter.coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
      · filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with z hz
        exact ⟨z, hED hz, rfl⟩
    have h2 : insert pole (pt '' D) ⊆ (pt '' X)ᶜ := insert_subset hpole (by
      rintro _ ⟨v, hv, rfl⟩ ⟨x, hx, h⟩
      exact connectedComponentIn_subset _ _ hv (OnePoint.coe_injective h ▸ hx))
    have h3 := h1.subset_connectedComponentIn (mem_insert _ _) h2
    exact fun v hv => h3 (mem_insert_of_mem _ ⟨v, hv, rfl⟩)

theorem mem_of_mem_frontier_component {X : Set ℂ} (hX : IsClosed X) {p q : ℂ} (hq : q ∈ frontier (connectedComponentIn Xᶜ p)) : q ∈ X := by
  by_contra hn
  have ho : IsOpen (connectedComponentIn Xᶜ p) := hX.isOpen_compl.connectedComponentIn
  have ho' : IsOpen (connectedComponentIn Xᶜ q) := hX.isOpen_compl.connectedComponentIn
  rw [ho.frontier_eq] at hq
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hq.1 _ ho' (mem_connectedComponentIn hn)
  have h1 := connectedComponentIn_eq hv1
  have h2 := connectedComponentIn_eq hv2
  exact hq.2 (h2 ▸ h1 ▸ mem_connectedComponentIn hn)

/-- The complement of a component of the complement of a connected closed set is connected. The words and proof are those of
`N59_1Fin.compl_component`; that module cannot be imported beside the radial data. -/
theorem preconnected_compl_of_component {X : Set ℂ} (hX : IsClosed X) (hc : IsPreconnected X) (hne : X.Nonempty) (p : ℂ) :
    IsPreconnected (connectedComponentIn Xᶜ p)ᶜ := by
  obtain ⟨x, hx⟩ := hne
  have hXW : X ⊆ (connectedComponentIn Xᶜ p)ᶜ := fun z hz h => (connectedComponentIn_subset _ _ h) hz
  refine isPreconnected_of_forall x fun z hz => ?_
  by_cases hzX : z ∈ X
  · exact ⟨X, hXW, hx, hzX, hc⟩
  set O := connectedComponentIn Xᶜ z with hO
  have hzO : z ∈ O := mem_connectedComponentIn hzX
  have hOo : IsOpen O := hX.isOpen_compl.connectedComponentIn
  have hOX : O ⊆ Xᶜ := connectedComponentIn_subset _ _
  have hOW : O ⊆ (connectedComponentIn Xᶜ p)ᶜ := fun v hv h => by
    have h1 := connectedComponentIn_eq hv
    have h2 := connectedComponentIn_eq h
    exact hz (h2 ▸ h1 ▸ hzO)
  obtain ⟨q, hq⟩ : (frontier O).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 : IsClopen O := isClopen_iff_frontier_eq_empty.2 h
    rcases isClopen_iff.1 h1 with h2 | h2
    · rw [h2] at hzO; exact hzO
    · exact (hOX (h2 ▸ mem_univ x)) hx
  have hqX : q ∈ X := mem_of_mem_frontier_component hX hq
  have h1 : IsPreconnected (insert q O) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset (frontier_subset_closure hq) subset_closure)
  refine ⟨X ∪ insert q O, union_subset hXW (insert_subset (hXW hqX) hOW), Or.inl hx, Or.inr (Or.inr hzO),
    hc.union q hqX (mem_insert _ _) h1⟩

end IGBlueprint.Lib.N80Hull

#print axioms IGBlueprint.Lib.N80Hull.preimage_unbounded
#print axioms IGBlueprint.Lib.N80Hull.preconnected_compl_of_component
