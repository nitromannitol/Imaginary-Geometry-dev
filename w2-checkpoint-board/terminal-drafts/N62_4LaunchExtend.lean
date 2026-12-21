import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N37_3MC

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4

/-- A closed first-exit edge avoided by the retained prefix has a strictly
later first-hit clock, including the case where the curve never hits it. -/
theorem firstTime_gt_prefix {c : Curve} {E : Set Sph} (hE : IsClosed E) {t : ℝ}
    (ht : t<1) (havoid : ∀ u∈Icc 0 t,c.run u∉E) : t<c.firstTime E := by
  by_contra! h
  rcases (N37_3.firstTime_le_iff hE c t).mp h with h'|⟨u,hu,he⟩
  · exact ht.not_ge h'
  · exact havoid u ⟨u.2.1,hu⟩ (by rwa [N1_2.run_eq_rep])

/-- The common stopped experiment extends both retained prefixes in a
common physical coordinate. The strict inequalities use the actual first
exit clocks, so no compact prefix can end at or beyond the new cut. -/
theorem launch_agreement_extends {N : Nest} (hN : N.valid) {A B : Launch}
    (hA : A.valid N) (hB : B.valid N) {c d : Curve}
    (hc0 : c.start=pt 0) (hd0 : d.start=pt 0)
    (hc : c.trace⊆closure half) (hd : d.trace⊆closure half)
    (he : A.segment N c=B.segment N d)
    {t s : ℝ} (ht : t<1) (hs : s<1)
    (htavoid : ∀ u∈Icc 0 t,c.run u∉A.embed '' N.inner.edge.trace)
    (hsavoid : ∀ u∈Icc 0 s,d.run u∉B.embed '' N.inner.edge.trace)
    {F G : SphereMap} {K₁ K₂ : Set Sph} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hFc : ContinuousOn F K₁) (hGc : ContinuousOn G K₂)
    (hAm : MapsTo A.embed (closure (onSphere N.outer.inside)) K₁)
    (hBm : MapsTo B.embed (closure (onSphere N.outer.inside)) K₂)
    (hcoord : EqOn (F ∘ A.embed) (G ∘ B.embed) (closure (onSphere N.outer.inside))) :
    ∃ b e, t<b ∧ b≤1 ∧ s<e ∧ e≤1 ∧ (c.part 0 b).map F=(d.part 0 e).map G := by
  let K := closure (onSphere N.outer.inside)
  have hAc : ContinuousOn A.embed K := hA.2.2.1
  have hBc : ContinuousOn B.embed K := hB.2.2.1
  have hEdge : N.inner.edge.trace⊆K := by
    intro z hz
    apply N4_1.closure_inner_subset hN
    apply frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact Or.inl hz
  have hE₁ : IsClosed (A.embed '' N.inner.edge.trace) :=
    ((N4_1.isCompact_trace _).image_of_continuousOn (hAc.mono hEdge)).isClosed
  have hE₂ : IsClosed (B.embed '' N.inner.edge.trace) :=
    ((N4_1.isCompact_trace _).image_of_continuousOn (hBc.mono hEdge)).isClosed
  obtain ⟨hcK,hcEq⟩ := N4_1.launch_segment_map_spec hN hA hc0 hc
  obtain ⟨hdK,hdEq⟩ := N4_1.launch_segment_map_spec hN hB hd0 hd
  refine ⟨c.firstTime _,d.firstTime _,firstTime_gt_prefix hE₁ ht htavoid,
    N2_9.firstTime_le_one _ _,firstTime_gt_prefix hE₂ hs hsavoid,N2_9.firstTime_le_one _ _,?_⟩
  change (c.through _).map F=(d.through _).map G
  rw [←hcEq,←hdEq,N17_2Chart.map_map isClosed_closure.isCompact hK₁ hcK hAc hAm hFc,
    N17_2Chart.map_map isClosed_closure.isCompact hK₂ hdK hBc hBm hGc,
    N17_2Chart.map_congr hcK hcoord,he]

end IGBlueprint.Lib.N62_4
