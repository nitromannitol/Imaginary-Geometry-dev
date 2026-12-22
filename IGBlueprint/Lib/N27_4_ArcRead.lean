import IGBlueprint.Lib.N27_4_MapArc

/-!
# Node 27.4: the points of a cap segment

The segment of a simple chord read through a launch starts at zero, is simple, and all its later points,
the last one included, lie in the outer cap and come from finite nonzero points of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

theorem zero_notMem_edge {B : Cap} (hB : B.valid) : pt 0 ∉ B.edge.trace := by
  rintro ⟨t, ht, he⟩
  have hinj : ∀ y : ℝ, pt 0 = realPt y → (0 : ℝ) = y := fun y h =>
    Complex.ofReal_injective (Complex.ofReal_zero.trans (OnePoint.coe_injective h))
  rcases ht.1.eq_or_lt with h0 | h0
  · have h1 : pt 0 = realPt B.l := by
      rw [← hB.2.2.2.1, ← he, ← h0]
      rfl
    exact hB.1.ne (hinj _ h1).symm
  rcases ht.2.eq_or_lt with h1 | h1
  · have h2 : pt 0 = realPt B.r := by
      rw [← hB.2.2.2.2.1, ← he, h1]
      rfl
    exact hB.2.1.ne (hinj _ h2)
  · obtain ⟨z, hz, hze⟩ : pt 0 ∈ half := hB.2.2.1.1.2.1 ⟨t, ⟨h0, h1⟩, he⟩
    have h2 : z = 0 := OnePoint.coe_injective hze
    have h3 : 0 < z.im := hz
    rw [h2, Complex.zero_im] at h3
    exact lt_irrefl _ h3

theorem firstTime_pos {c : Curve} {E : Set Sph} (hE : IsClosed E) (h : c.run 0 ∉ E) :
    0 < c.firstTime E := by
  have ho : IsOpen {t : ℝ | c.run t ∉ E} :=
    hE.isOpen_compl.preimage (N17_2Window.continuous_run c)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho 0 h
  have hle : min δ 1 ≤ c.firstTime E := by
    refine le_csInf ⟨1, Or.inl rfl⟩ ?_
    rintro t (rfl | ⟨ht, hte⟩)
    · exact min_le_right _ _
    · by_contra hlt
      have h1 : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact (not_le.1 hlt).trans_le (min_le_left _ _)
      have h2 : c.run t ∉ E := hb h1
      exact h2 hte
  exact (lt_min hδ one_pos).trans_le hle

theorem start_through_eq (c : Curve) (E : Set Sph) : (c.through E).start = c.start := by
  unfold Curve.through
  rw [N4_5B.part_eq, N4_3Rep.start_ofRaw]
  show c.run (0 + (c.firstTime E - 0) * ((0 : unitInterval) : ℝ)) = c.run 0
  rw [Set.Icc.coe_zero, mul_zero, zero_add]

theorem arc_read {N : Nest} {L : Launch} {c : Curve}
    (hN : N.valid) (hL : L.valid N) (h0 : c.start = pt 0)
    (ht : c.trace ⊆ closure half) (hs : c.Simple)
    (hi : ∀ p ∈ c.trace, p ≠ pt 0 → p ≠ pole → p ∈ half) :
    let d := L.segment N c
    d.start = pt 0 ∧ d.Simple ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, ∃ z ∈ points N.outer.inside, d.run u = pt z ∧
        L.embed (pt z) ∈ c.trace ∧ L.embed (pt z) ≠ pt 0 ∧ L.embed (pt z) ≠ pole := by
  intro d
  have hinj : InjOn L.embed (closure (onSphere N.outer.inside)) := hL.2.2.2.1
  have hKK := N4_1.closure_inner_subset hN
  have h0in : pt 0 ∈ closure (onSphere N.inner.inside) :=
    N4_1.realPt_mem_closure hN.1 ⟨hN.1.1.le, hN.1.2.1.le⟩
  have hedge : N.inner.edge.trace ⊆ closure (onSphere N.inner.inside) := by
    refine Subset.trans ?_ frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact subset_union_left
  have h0' : c.run 0 = pt 0 := h0
  have h0E : c.run 0 ∉ L.embed '' N.inner.edge.trace := by
    rintro ⟨y, hy, hye⟩
    have h1 : L.embed y = L.embed (pt 0) := hye.trans (h0'.trans hL.2.1.symm)
    have h2 : y = pt 0 := hinj (hKK (hedge hy)) (hKK h0in) h1
    rw [h2] at hy
    exact zero_notMem_edge hN.1 hy
  have hpos := firstTime_pos (N4_1.isClosed_E hN hL) h0E
  let t : Curve := c.through (L.embed '' N.inner.edge.trace)
  have hts : t.Simple := N4_5B.simple_part hs le_rfl hpos (N4_1.firstTime_mem c _).2
  have ht0 : t.start = pt 0 := (start_through_eq c _).trans h0
  have htr : t.trace ⊆ L.embed '' closure (onSphere N.inner.inside) :=
    N4_1.segment_trace_subset hN hL h0 ht
  have hInv : ∀ y ∈ closure (onSphere N.inner.inside),
      InverseOn L.embed (closure (onSphere N.outer.inside)) (L.embed y) = y := fun y hy => by
    have h := Classical.epsilon_spec (show ∃ x, x ∈ closure (onSphere N.outer.inside) ∧
      L.embed x = L.embed y from ⟨y, hKK hy, rfl⟩)
    exact hinj h.1 (hKK hy) h.2
  have hii : InjOn (InverseOn L.embed (closure (onSphere N.outer.inside)))
      (L.embed '' closure (onSphere N.inner.inside)) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    rw [hInv y hy, hInv y' hy'] at h
    rw [h]
  have hcK := N4_1.isCompact_F hN hL
  have hcI := N4_1.continuousOn_inverseOn hN hL
  obtain ⟨hds, hdt⟩ := map_simple_trace hcK htr hcI hii hts
  have hd0 : d.start = pt 0 := by
    refine (start_map_eq hcK htr hcI).trans ?_
    rw [ht0]
    have h := hInv _ h0in
    rw [hL.2.1] at h
    exact h
  refine ⟨hd0, hds, fun u hu => ?_⟩
  have hu01 : u ∈ unitInterval := ⟨hu.1.le, hu.2⟩
  have hmem : d.run u ∈ InverseOn L.embed (closure (onSphere N.outer.inside)) '' t.trace := by
    rw [← hdt]
    exact ⟨u, hu01, rfl⟩
  obtain ⟨_, hy, hye⟩ := hmem
  obtain ⟨p, hp, rfl⟩ := htr hy
  rw [hInv p hp] at hye
  have hyc : L.embed p ∈ c.trace := by
    obtain ⟨v, hv, hve⟩ := N4_1.trace_through_subset c _ hy
    exact ⟨v, ⟨hv.1, hv.2.trans (N4_1.firstTime_mem c _).2⟩, hve⟩
  have hp0 : L.embed p ≠ pt 0 := fun h => by
    have h1 : p = pt 0 := hinj (hKK hp) (hKK h0in) (h.trans hL.2.1.symm)
    have h2 : d.run u = d.run 0 := hye.symm.trans (h1.trans hd0.symm)
    exact hu.1.ne' (hds hu01 ⟨le_rfl, zero_le_one⟩ h2)
  have hpp : L.embed p ≠ pole := fun h => hL.2.2.2.2.2.1 ⟨p, hKK hp, h⟩
  have hph := hi _ hyc hp0 hpp
  obtain ⟨-, hMv, -, ⟨-, -, hIM, hIMd⟩, hMl, hMr, hMO, -⟩ := id hN
  have hpm : p ∈ onSphere N.middle.inside := by
    by_contra hn
    have hfr : p ∈ frontier (onSphere N.middle.inside) := by
      rw [(N4_1.isOpen_onSphere _).frontier_eq]
      exact ⟨closure_mono hIM hp, hn⟩
    rw [N4_1.frontier_of_valid hMv] at hfr
    rcases hfr with h | ⟨x, hx, hxp⟩
    · exact Set.disjoint_left.1 hIMd hp h
    · have hxo : x ∈ N.outer.flat := ⟨hMl.le.trans hx.1, hx.2.trans hMr.le⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, hreal⟩ := id hL
      rw [← hxp, hreal x hxo] at hph
      obtain ⟨z, hz, hze⟩ := hph
      have h1 : z = ((L.wall x : ℝ) : ℂ) := OnePoint.coe_injective hze
      have h2 : 0 < z.im := hz
      rw [h1, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
  obtain ⟨z, hz, hze⟩ := hMO hpm
  refine ⟨z, hz, ?_, ?_, ?_, ?_⟩
  · exact hye.symm.trans hze.symm
  · rw [hze]; exact hyc
  · rw [hze]; exact hp0
  · rw [hze]; exact hpp

end IGBlueprint.Lib.N27_4
