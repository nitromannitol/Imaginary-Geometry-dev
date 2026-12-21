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

/-- A connected polygon attached to the closed disk exterior supplies
the compact connected base obstacle. The empty polygon is also allowed. -/
theorem base_obstacle_connected {c : ℂ} {r : ℝ} (hr : 0 < r)
    {I : Finset SquareIndex}
    (hI : closedUnion I = ∅ ∨ IsConnected (closedUnion I) ∧
      ((ball c r)ᶜ ∩ closedUnion I).Nonempty) :
    IsConnected ((pt '' ball c r)ᶜ ∪ pt '' closedUnion I) := by
  have hExt := (ball_exterior c hr).2.1
  rcases hI with hEmpty | ⟨hConn,z,hz,hzI⟩
  · simpa [hEmpty] using hExt
  · refine IsConnected.union ⟨pt z,?_,mem_image_of_mem pt hzI⟩ hExt
      (hConn.image pt OnePoint.continuous_coe.continuousOn)
    rintro ⟨w,hw,hEq⟩
    exact hz (OnePoint.coe_injective hEq ▸ hw)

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

/-- The two rational helper cuts admit an extended disk chart on a
component selected by a rational basepoint, with both full open
continuations in the same component. The raw histories are the
actual record prefixes, including the exterior attachment points. -/
theorem exists_rational_common_chart {c₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {I : Finset SquareIndex} {D : Set ℂ}
    (hD : IsComp (ball c₀ r \ closedUnion I) D)
    (hBase : IsConnected ((pt '' ball c₀ r)ᶜ ∪ pt '' closedUnion I))
    {a b A B : Passage} {k e f u U v V : ℝ} {N M : Set ℂ}
    (c : Cut a A k e u v D N) (d : Cut b B k f U V D M)
    (he : a.pos e ∈ frontier D) (hf : b.pos f ∈ frontier D)
    (hNM : Disjoint N M) (hNB : Disjoint N (b.pos '' Ioc f V))
    (hMA : Disjoint M (a.pos '' Ioc e v))
    {s t : ℝ} (hs : s ∈ Icc u v) (ht : t ∈ Icc U V) (hMeet : a.pos s = b.pos t)
    (P Q : RawCurve) (hP : range P = pt '' A.earlier c.q)
    (hQ : range Q = pt '' B.earlier d.q) :
    ∃ j : ℚ × ℚ × ℚ,
      let S := connectedComponentIn (ball c₀ r \ (closedUnion I ∪ pt ⁻¹' range P ∪ pt ⁻¹' range Q)) (N14_1.ctr j)
      N14_1.ctr j ∈ S ∧ a.pos s ∈ S ∧
      A.pos '' Ioc (c.q : ℝ) c.stop ⊆ S ∧ B.pos '' Ioc (d.q : ℝ) d.stop ⊆ S ∧
      ∃ F, Extended F disc (pt '' S) := by
  let K := A.earlier c.q ∪ B.earlier d.q
  let O := ball c₀ r \ closedUnion I
  let X := ball c₀ r \ (closedUnion I ∪ pt ⁻¹' range P ∪ pt ⁻¹' range Q)
  let x := a.pos s
  obtain ⟨hA,hB⟩ := common_component c d hNM hNB hMA hs ht hMeet
  have hX₀ : x ∈ connectedComponentIn (D \ K) x :=
    hA ⟨c.clock s,c.clock_range hs,(c.point_eq s hs).symm⟩
  have hx : x ∈ D \ K := connectedComponentIn_subset _ _ hX₀
  have hPreP : pt ⁻¹' range P = A.earlier c.q := by
    rw [hP]
    ext z
    exact ⟨fun ⟨w,hw,heq⟩=>OnePoint.coe_injective heq ▸ hw,fun hz=>⟨z,hz,rfl⟩⟩
  have hPreQ : pt ⁻¹' range Q = B.earlier d.q := by
    rw [hQ]
    ext z
    exact ⟨fun ⟨w,hw,heq⟩=>OnePoint.coe_injective heq ▸ hw,fun hz=>⟨z,hz,rfl⟩⟩
  have hX : X = O \ K := by
    unfold X O K
    rw [hPreP,hPreQ]
    ext z
    simp only [mem_sdiff,mem_union]
    tauto
  have hS : connectedComponentIn (D \ K) x = connectedComponentIn X x := by
    rw [hX]
    exact nested_component_eq hD hx
  have hOpen : IsOpen X := isOpen_ball.sdiff (((isCompact_union I).isClosed.union
    (isCompact_range P.continuous).isClosed.preimage OnePoint.continuous_coe).union
    ((isCompact_range Q.continuous).isClosed.preimage OnePoint.continuous_coe))
  have hxS : x ∈ connectedComponentIn X x := hS ▸ hX₀
  obtain ⟨j,hj,hjS,_⟩ := N14_1.exists_rat_ball hOpen.connectedComponentIn hxS
  have hj' : N14_1.ctr j ∈ connectedComponentIn X x := hjS (mem_closedBall_self hj.le)
  have hComp := connectedComponentIn_eq hj'
  have hjX : N14_1.ctr j ∈ X := connectedComponentIn_subset _ _ hj'
  have hConn := connected_obstacle hD hBase P Q hP hQ he hf c.entry_old d.entry_old
  obtain ⟨F,hF⟩ := exists_common_chart c₀ hr I P Q hConn hjX
  refine ⟨j,mem_connectedComponentIn hjX,hComp ▸ hxS,?_,?_,F,hF⟩
  · exact hA.trans (by rw [hS,hComp])
  · exact hB.trans (by rw [hS,hComp])

end IGBlueprint.Lib.N27_5RecruitedChart

#print axioms IGBlueprint.Lib.N27_5RecruitedChart.exists_raw_history
#print axioms IGBlueprint.Lib.N27_5RecruitedChart.component_entry_in_obstacle
#print axioms IGBlueprint.Lib.N27_5RecruitedChart.connected_obstacle
#print axioms IGBlueprint.Lib.N27_5RecruitedChart.nested_component_eq

#print axioms IGBlueprint.Lib.N27_5RecruitedChart.exists_rational_common_chart

#print axioms IGBlueprint.Lib.N27_5RecruitedChart.base_obstacle_connected
