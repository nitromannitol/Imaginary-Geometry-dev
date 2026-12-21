import IGBlueprint.Lib.N4_1ProtectedHullData
import IGBlueprint.Lib.N4_1ProtectedFilling
import IGBlueprint.Lib.N4_1CommonInitialChart
import IGBlueprint.Lib.N4_1CommonBuffer
import IGBlueprint.Lib.N4_1ReferenceCap

/-! A common compact physical trace encloses the same physical points
in the two launch coordinates, including all sealed components. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem paired_physical_fill {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {q : ℝ} (hAB : A.matchesOn N q B)
    {Γ : Set ℂ} (hΓ : IsCompact Γ) (hΓC : Γ⊆closure (points N.inner.inside))
    (hKA : IsHPHull (fillH (localCoord A.embed '' Γ)))
    (hKB : IsHPHull (fillH (localCoord B.embed '' Γ))) :
    ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fillH (localCoord A.embed '' Γ) ↔
      localCoord B.embed z∈fillH (localCoord B.embed '' Γ) := by
  obtain ⟨L,R,x,hL,hRi,hRx,hxm,hm⟩ := exists_common_buffer hN hA hAB
  have hx : x∈Ioo N.inner.r N.middle.r := ⟨hRi.trans hRx,hxm⟩
  let KA := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
  let KB := H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)
  have hEA : IsHPHull KA := launch_target_outer_hull hN hA hx
  have hEB : IsHPHull KB := launch_target_outer_hull hN hB hx
  let φ := mapOut KA
  let ψ := mapOut KB
  have hφ : IsMapOut KA φ := isMapOut_mapOut hEA
  have hψ : IsMapOut KB ψ := isMapOut_mapOut hEB
  obtain ⟨c,hc,_,hchart⟩ := common_initial_chart hN hA hB hx hL.1.le hL.2 hRi hRx hEA hEB hφ hψ
  let C := closure (points N.inner.inside)
  let CA := launchClosedCap N A
  let CB := launchClosedCap N B
  let gA := targetInitialChart (A.wall x) φ
  let gB := targetInitialChart (B.wall x) ψ
  let fA := localCoord A.embed
  let fB := localCoord B.embed
  let DA := fillH (fA '' Γ)
  let DB := fillH (fB '' Γ)
  obtain ⟨hAa,hAlr,hAra,hCA,hCAH,hAf,_,hACU,hAclear⟩ := launch_initial_chart_data hN hA hx hL.1.le hL.2 hRi hRx
  obtain ⟨hBa,hBlr,hBra,hCB,hCBH,hBf,_,hBCU,hBclear⟩ := launch_initial_chart_data hN hB hx hL.1.le hL.2 hRi hRx
  obtain ⟨hAfc,hAfi⟩ := launch_closed_outer_coordinate hA
  obtain ⟨hBfc,hBfi⟩ := launch_closed_outer_coordinate hB
  have hCsub : C⊆closure (points N.outer.inside) := closure_mono (inner_subset_outer hN)
  have hΓA : IsCompact (fA '' Γ) := hΓ.image_of_continuousOn (hAfc.mono (hΓC.trans hCsub))
  have hΓB : IsCompact (fB '' Γ) := hΓ.image_of_continuousOn (hBfc.mono (hΓC.trans hCsub))
  have hDA : DA⊆CA := (fillH_mono (image_mono hΓC)).trans hAf
  have hDB : DB⊆CB := (fillH_mono (image_mono hΓC)).trans hBf
  have hfillA : fillH (gA '' (fA '' Γ))=gA '' DA := protected_chart_filling hCA hCAH hAf hΓA
    (image_mono hΓC) hKA hAa hAlr hAra hEA hφ hAclear hACU
  have hfillB : fillH (gB '' (fB '' Γ))=gB '' DB := protected_chart_filling hCB hCBH hBf hΓB
    (image_mono hΓC) hKB hBa hBlr hBra hEB hψ hBclear hBCU
  let e := affHomeo c hc 0
  have he (z : ℂ) (hz : z∈C) : gB (fB z)=e (gA (fA z)) := by
    simpa only [e,coe_affHomeo,ofReal_zero,add_zero] using hchart z hz
  have hTrace : gB '' (fB '' Γ)=e '' (gA '' (fA '' Γ)) := by
    rw [image_image,image_image,image_image]
    exact EqOn.image_eq fun z hz => he z (hΓC hz)
  have hFill : gB '' DB=e '' (gA '' DA) := by rw [←hfillB,hTrace,fillH_image_affHomeo,←hfillA]
  obtain ⟨_,hiA,_,_⟩ := targetInitialChart_local hAa hAlr hAra hEA hφ hAclear
  obtain ⟨_,hiB,_,_⟩ := targetInitialChart_local hBa hBlr hBra hEB hψ hBclear
  have hsubA : CA⊆targetChartDomain (A.wall x) (A.wall L) (A.wall R) KA∩Hbar := fun z hz => ⟨hACU hz,hCAH hz⟩
  have hsubB : CB⊆targetChartDomain (B.wall x) (B.wall L) (B.wall R) KB∩Hbar := fun z hz => ⟨hBCU hz,hCBH hz⟩
  have hgiA : InjOn gA CA := hiA.mono hsubA
  have hgiB : InjOn gB CB := hiB.mono hsubB
  intro z hz
  constructor
  · intro h
    obtain ⟨v,hv,hvz⟩ := hDA h
    have hzC : z∈C := (hAfi (hCsub hv) hz hvz) ▸ hv
    have hmem : gB (fB z)∈gB '' DB := by rw [he z hzC,hFill]; exact ⟨_,⟨_,h,rfl⟩,rfl⟩
    obtain ⟨w,hw,heq⟩ := hmem
    exact (hgiB (hDB hw) ⟨z,hzC,rfl⟩ heq) ▸ hw
  · intro h
    obtain ⟨v,hv,hvz⟩ := hDB h
    have hzC : z∈C := (hBfi (hCsub hv) hz hvz) ▸ hv
    have hmem : e (gA (fA z))∈e '' (gA '' DA) := by rw [←he z hzC,←hFill]; exact ⟨_,h,rfl⟩
    obtain ⟨w,hw,heq⟩ := e.injective.mem_set_image.1 hmem
    exact (hgiA (hDA hw) ⟨z,hzC,rfl⟩ heq) ▸ hw

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.paired_physical_fill
