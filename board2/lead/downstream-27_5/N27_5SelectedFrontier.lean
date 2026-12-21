import IGBlueprint.Lib.N27_5ExposedCollar

/-! Both selected rational launches are genuine frontier points of
the common component, clear of the other closed history. The common
component is exactly the residual component after the two cuts in
the original entry region. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5SelectedFrontier
open N27_5SelectedGeometry N27_5RecruitedChart N27_5RecruitedCut N27_5FreshCover
open N27_5RationalSquares

/-- At the initial point of a continuous positive postcut tail, all
subsequent visits in the component imply closure membership there. -/
theorem launch_mem_closure {A : Passage} {q v : ℝ} (h : A.freshInterval q v)
    {S : Set ℂ} (hTail : A.pos '' Ioc q v⊆S) : A.pos q∈closure S := by
  have hc := (freshInterval_geometry h).1
  have hT : Tendsto A.pos (𝓝[>] q) (𝓝 (A.pos q)) :=
    (hc q ⟨le_rfl,h.1.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT h.1) (fun _ hx=>⟨hx.1.le,hx.2⟩))
  apply isClosed_closure.mem_of_tendsto hT
  filter_upwards [Ioc_mem_nhdsGT h.1] with w hw
  exact subset_closure (hTail (mem_image_of_mem _ hw))

/-- The selected common domain has the literal description using the
entry component and both complete stopped histories. -/
theorem domain_eq_residual {a b : Passage} {A : ℕ→Passage} {J L : Set ℕ}
    {k r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b A k r R s t v V c ρ J L) :
    g.domain = connectedComponentIn (g.region.domain \\ ((A g.i).earlier g.cutA.q ∪
      (A g.j).earlier g.cutB.q)) (a.pos s) := by
  let O := ball c ρ\\closedUnion g.region.polygon
  let K := (A g.i).earlier g.cutA.q ∪ (A g.j).earlier g.cutB.q
  let X := ball c ρ\\(closedUnion g.region.polygon ∪ pt ⁻¹' range g.P ∪ pt ⁻¹' range g.Q)
  have hPreP : pt ⁻¹' range g.P = (A g.i).earlier g.cutA.q := by
    rw [g.rangeP]
    ext z
    exact ⟨fun ⟨w,hw,he⟩=>OnePoint.coe_injective he ▸ hw,fun hz=>⟨z,hz,rfl⟩⟩
  have hPreQ : pt ⁻¹' range g.Q = (A g.j).earlier g.cutB.q := by
    rw [g.rangeQ]
    ext z
    exact ⟨fun ⟨w,hw,he⟩=>OnePoint.coe_injective he ▸ hw,fun hz=>⟨z,hz,rfl⟩⟩
  have hX : X=O\\K := by
    unfold X O K
    rw [hPreP,hPreQ]
    ext z
    simp only [mem_sdiff,mem_union]
    tauto
  have hx : a.pos s∈connectedComponentIn X (N14_1.ctr g.base) := g.domain_eq ▸ g.meeting_mem
  have hx' : a.pos s∈O\\K := hX ▸ connectedComponentIn_subset _ _ hx
  have hD : IsComp O g.region.domain := by
    have hg := g.region.domain_nonempty
    rw [g.region.domain_eq] at hg ⊢
    exact ⟨a.pos s,connectedComponentIn_subset _ _ hg,rfl⟩
  rw [g.domain_eq,show connectedComponentIn X (N14_1.ctr g.base)=connectedComponentIn X (a.pos s) from connectedComponentIn_eq hx,hX]
  exact (nested_component_eq hD ⟨g.region.domain_nonempty,hx'.2⟩).symm

/-- Each original helper launch touches the common boundary in the
open entry region and avoids the entire opposite stopped history. -/
theorem launch_frontiers {a b : Passage} {A : ℕ→Passage} {J L : Set ℕ}
    {k r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b A k r R s t v V c ρ J L) :
    (A g.i).pos g.cutA.q ∈ frontier g.domain ∩ (g.region.domain\\(A g.j).earlier g.cutB.q) ∧
    (A g.j).pos g.cutB.q ∈ frontier g.domain ∩ (g.region.domain\\(A g.i).earlier g.cutA.q) := by
  obtain ⟨_,hAB,hBA⟩ := separated_cuts g.cutA g.cutB g.near_disjoint g.nearA_clear g.nearB_clear
  have ha : (A g.i).pos g.cutA.q ∈ (A g.i).pos '' Icc (g.cutA.q:ℝ) g.cutA.stop :=
    mem_image_of_mem _ ⟨le_rfl,g.cutA.fresh.1.le⟩
  have hb : (A g.j).pos g.cutB.q ∈ (A g.j).pos '' Icc (g.cutB.q:ℝ) g.cutB.stop :=
    mem_image_of_mem _ ⟨le_rfl,g.cutB.fresh.1.le⟩
  have haOld : (A g.i).pos g.cutA.q ∈ (A g.i).earlier g.cutA.q :=
    subset_closure (mem_image_of_mem _ ⟨g.cutA.fresh.2.1 ⟨le_rfl,g.cutA.fresh.1.le⟩,le_rfl⟩)
  have hbOld : (A g.j).pos g.cutB.q ∈ (A g.j).earlier g.cutB.q :=
    subset_closure (mem_image_of_mem _ ⟨g.cutB.fresh.2.1 ⟨le_rfl,g.cutB.fresh.1.le⟩,le_rfl⟩)
  have haNot : (A g.i).pos g.cutA.q∉g.domain := by
    rw [domain_eq_residual g]
    intro h
    exact (connectedComponentIn_subset _ _ h).2 (Or.inl haOld)
  have hbNot : (A g.j).pos g.cutB.q∉g.domain := by
    rw [domain_eq_residual g]
    intro h
    exact (connectedComponentIn_subset _ _ h).2 (Or.inr hbOld)
  exact ⟨⟨⟨launch_mem_closure g.cutA.fresh g.tailA,fun h=>haNot (interior_subset h)⟩,
    g.cutA.interior ha,fun h=>Set.disjoint_left.1 hBA h ha⟩,
    ⟨⟨launch_mem_closure g.cutB.fresh g.tailB,fun h=>hbNot (interior_subset h)⟩,
    g.cutB.interior hb,fun h=>Set.disjoint_left.1 hAB h hb⟩⟩

end IGBlueprint.Lib.N27_5SelectedFrontier

#print axioms IGBlueprint.Lib.N27_5SelectedFrontier.launch_mem_closure
#print axioms IGBlueprint.Lib.N27_5SelectedFrontier.domain_eq_residual
#print axioms IGBlueprint.Lib.N27_5SelectedFrontier.launch_frontiers
