import IGBlueprint.Lib.N27_5RecruitedCut
import IGBlueprint.Lib.N27_5CommonUniformization

/-! The actual two compact histories attach to the exterior of the
original rational observation region. The extended common chart is
therefore available for their actual joint residual component. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5RecruitedChart
open N27_5RecruitedCut N27_5CommonUniformization N27_5RationalSquares
open N27_5LiveHistory N27_5SampleLiveLog N30_1PrefixParts

/-- The physical stopped prefix has a continuous raw representative
whose range is literally the whole closed earlier history. -/
theorem exists_raw_history {U : Window} {z : ℂ} {γ : Ray}
    (hL : LiveLogGood (around U z) γ) (hH : LiveHistoryGood (around U z) γ)
    (p : Seed) (θ : ℝ) (j : ℤ) {q : ℝ} (hq : Ray.live (around U z) γ q) :
    ∃ P : RawCurve, range P = pt '' (Passage.fromRay U z γ p θ j).earlier q := by
  let e := Ray.atClock (around U z) γ q
  obtain ⟨hc,h0,_⟩ := hH q hq
  let η (u : ℝ) := e.η u+z
  have hη : ContinuousOn η (Iic q) := (hc.add continuous_const).continuousOn
  have hη0 : Tendsto η atBot (𝓝 z) := by simpa [η] using h0.add tendsto_const_nhds (c:=z)
  refine ⟨prefixRaw η z q hη hη0,?_⟩
  rw [range_prefixRaw,earlier_eq_marked_trace hL hH p θ j hq]
  congr 1
  change insert z ((fun u => e.η u+z) '' Iic q) = (fun w : ℂ => w+z) '' insert 0 (e.η '' Iic q)
  rw [image_insert,image_image,zero_add] <;> rfl

/-- Every boundary entry of the selected component hits either the
closed exterior of the disk or the attached rational polygon. -/
theorem component_entry_in_obstacle {c : ℂ} {r : ℝ} {I : Finset SquareIndex}
    {D : Set ℂ} (hD : IsComp (ball c r \\ closedUnion I) D)
    {z : ℂ} (hz : z ∈ frontier D) :
    pt z ∈ (pt '' ball c r)ᶜ ∪ pt '' closedUnion I := by
  have hOut := SphereTopology.frontier_subset_compl_of_isComp
    (isOpen_ball.sdiff (isCompact_union I).isClosed) hD hz
  by_cases hb : z ∈ ball c r
  · exact Or.inr (mem_image_of_mem _ (by by_contra hn; exact hOut ⟨hb,hn⟩))
  · exact Or.inl (fun ⟨w,hw,he⟩=>hb (OnePoint.coe_injective he ▸ hw))

/-- The actual two new histories connect to the same exterior.
This proves the exact compact connected obstacle premise of the
extended common Riemann chart. -/
theorem connected_obstacle {c : ℂ} {r : ℝ} {I : Finset SquareIndex}
    {D : Set ℂ} (hD : IsComp (ball c r \\ closedUnion I) D)
    (hBase : IsConnected ((pt '' ball c r)ᶜ ∪ pt '' closedUnion I))
    {A B : Passage} {s t : ℝ} (P Q : RawCurve)
    (hP : range P = pt '' A.earlier s) (hQ : range Q = pt '' B.earlier t)
    {z w : ℂ} (hz : z ∈ frontier D) (hw : w ∈ frontier D)
    (hzP : z ∈ A.earlier s) (hwQ : w ∈ B.earlier t) :
    IsConnected (((pt '' ball c r)ᶜ ∪ pt '' closedUnion I) ∪ range P ∪ range Q) := by
  have hFirst : IsConnected (((pt '' ball c r)ᶜ ∪ pt '' closedUnion I) ∪ range P) :=
    IsConnected.union ⟨pt z,component_entry_in_obstacle hD hz,hP.symm ▸ mem_image_of_mem pt hzP⟩
      hBase (isConnected_range P.continuous)
  exact IsConnected.union ⟨pt w,Or.inl (component_entry_in_obstacle hD hw),
    hQ.symm ▸ mem_image_of_mem pt hwQ⟩ hFirst (isConnected_range Q.continuous)

/-- The component from the recruited arcs also equals the component of
the original disk-minus-polygon-minus-histories observation. -/
theorem nested_component_eq {O D K : Set ℂ} {x : ℂ}
    (hD : IsComp O D) (hx : x ∈ D \\ K) :
    connectedComponentIn (D \\ K) x = connectedComponentIn (O \\ K) x := by
  obtain ⟨y,hy,rfl⟩ := hD
  have hx' : connectedComponentIn O x = connectedComponentIn O y := (connectedComponentIn_eq hx.1).symm
  apply subset_antisymm
  · exact connectedComponentIn_mono _ (fun _ h=>⟨connectedComponentIn_subset _ _ h.1,h.2⟩)
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨connectedComponentIn_subset _ _ hx.1,hx.2⟩)
    intro z hz
    have hzO := connectedComponentIn_subset _ _ hz
    have hzD : z ∈ connectedComponentIn O x := connectedComponentIn_mono x diff_subset hz
    exact ⟨hx' ▸ hzD,hzO.2⟩

end IGBlueprint.Lib.N27_5RecruitedChart

#print axioms IGBlueprint.Lib.N27_5RecruitedChart.exists_raw_history
#print axioms IGBlueprint.Lib.N27_5RecruitedChart.component_entry_in_obstacle
#print axioms IGBlueprint.Lib.N27_5RecruitedChart.connected_obstacle
#print axioms IGBlueprint.Lib.N27_5RecruitedChart.nested_component_eq
