import IGBlueprint.Lib.N4_1ReferenceCap
import IGBlueprint.Lib.N4_1ReferenceCapStop
import IGBlueprint.Lib.N4_1LaunchInverse

/-! The reference observation is the directed cut at the common image
edge, read back through the compact inverse of the physical chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem cap_root_off_edge {N : Nest} (hN : N.valid) : pt 0∉N.inner.edge.trace := by
  rintro ⟨t,ht,he⟩
  have ht0 : 0≤t := ht.1
  have ht1 : t≤1 := ht.2
  rcases lt_or_eq_of_le ht0 with h0|h0 <;> rcases lt_or_eq_of_le ht1 with h1|h1
  · have h := hN.1.2.2.1.1.2.1 (show pt 0∈N.inner.edge.openTrace from ⟨t,⟨h0,h1⟩,he⟩)
    obtain ⟨z,hz,hz'⟩ := h
    have hz0 : z=0 := OnePoint.coe_injective hz'
    exact (lt_irrefl (0:ℝ)) (by simpa [hz0] using (show 0<z.im from hz))
  · rw [h1,← Curve.finish,hN.1.2.2.2.2.1] at he
    exact hN.1.2.1.ne' (by simpa [realPt] using congrArg Complex.re (OnePoint.coe_injective he))
  · rw [← h0,← Curve.start,hN.1.2.2.2.1] at he
    exact hN.1.1.ne (by simpa [realPt] using congrArg Complex.re (OnePoint.coe_injective he))
  · linarith

theorem launch_edge_root_off {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    (0:ℂ)∉launchCapEdge N A := by
  intro h
  have hp : pt 0∈A.embed '' N.inner.edge.trace := by rw [←launchCapEdge_pt hN hA]; exact ⟨0,h,rfl⟩
  obtain ⟨p,hp,he⟩ := hp
  have hpcl : p∈closure (onSphere N.inner.inside) :=
    frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hz : (0:ℂ)∈closure (points N.inner.inside) :=
    cap_real_mem_closure hN.1 (show 0∈N.inner.flat from ⟨hN.1.1.le,hN.1.2.1.le⟩)
  have hzcl : pt 0∈closure (onSphere N.inner.inside) :=
    map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _)
  have hep := hA.2.2.2.1 (closure_inner_subset hN hpcl) (closure_inner_subset hN hzcl) (he.trans hA.2.1.symm)
  exact cap_root_off_edge hN (hep ▸ hp)

theorem reference_image_geometry {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    let C := targetInitialChart (A.wall x) φ '' launchClosedCap N A
    let J := targetInitialChart (A.wall x) φ '' launchCapEdge N A
    IsCompact C ∧ IsCompact J ∧ (0:ℂ)∈C ∧ (0:ℂ)∉J ∧
      ∀ z∈C, z∉J → ∃ ε>0, ball z ε∩Hbar⊆C := by
  intro C J
  let f := targetInitialChart (A.wall x) φ
  obtain ⟨ha,hlr,hra,hC,hCH,hfill,hzero,hCU,hclear⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨hd,hi,hH,hR⟩ := targetInitialChart_local ha hlr hra hE hφ hclear
  have hsub : launchClosedCap N A⊆targetChartDomain (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))∩Hbar :=
    fun z hz => ⟨hCU hz,hCH hz⟩
  have hfc : ContinuousOn f (launchClosedCap N A) := fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt
  have hfi : InjOn f (launchClosedCap N A) := hi.mono hsub
  have hf0 : f 0=0 := by
    apply Complex.ext
    · simp [f,targetInitialChart,Sec7.targetChange]
    · exact hR 0 (hCU hzero) (by simp)
  have hJ := launchCapEdge_subset hN hA
  refine ⟨hC.image_of_continuousOn hfc,(isCompact_launchCapEdge hN hA).image_of_continuousOn (hfc.mono hJ),
    ⟨0,hzero,hf0⟩,?_,?_⟩
  · rintro ⟨z,hz,he⟩
    exact launch_edge_root_off hN hA ((hfi (hJ hz) hzero (he.trans hf0.symm)) ▸ hz)
  · exact image_cap_local_ball hC hCH hJ hfc hfi
      (fun z hz => hH ⟨hCU hz.1,hz.2⟩)
      (fun z hz => hR z (hCU hz))
      (fun z hz => (hd z (hsub hz.1)).differentiableWithinAt)
      (fun z hz hn => launch_cap_local_ball hN hA hz hn)

theorem reference_image_stop {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {b : Stage} (hb : b.generated) (hpos : 0<b.life) :
    let C := targetInitialChart (A.wall x) φ '' launchClosedCap N A
    let J := targetInitialChart (A.wall x) φ '' launchCapEdge N A
    ∃ T : ℝ≥0, 0<T ∧ (T:ℝ≥0∞)≤b.life ∧ (∀ t<T, b.η t∉J) ∧
      ((T:ℝ≥0∞)=b.life ∨ b.η T∈J) ∧ b.η '' Icc 0 T⊆C := by
  obtain ⟨hC,hJ,h0,h0J,hloc⟩ := reference_image_geometry hN hA hx hL hLi hRi hRx hE hφ
  exact finite_reference_cap_stop hC hJ.isClosed h0 h0J hloc hb hpos

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_image_stop
