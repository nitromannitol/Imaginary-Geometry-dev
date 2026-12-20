import IGBlueprint.Lib.N59_2ComparisonDomain
import IGBlueprint.Lib.N59_2CoverFarReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A sufficiently far finite upper-half-plane point lies in the
physical comparison domain whenever the cover neighborhood contains
its opening at infinity. The same holds in the source hydro chart. -/
theorem joined_far_domains {A B : Curve} {u : ℂ} (hu : u∈H)
    (hA0 : ∃ t : ℝ,A.start=realPt t) (hB0 : ∃ t : ℝ,B.start=realPt t)
    (hA : A.trace⊆closure half\{pole}) (hB : B.trace⊆closure half\{pole})
    {N : Set Sph} (hN : IsOpen N) (hNPole : pole∈N) :
    ∃ R>0,(∀ z∈H,R<‖z‖ → z∈joinedPhysicalDomain A B u N) ∧
      (∀ z∈H,R<‖z‖ → z∈joinedSourceDomain A B u N) := by
  let EA := A.halfCut.exterior 1
  let EB := B.halfCut.exterior 1
  let P := coverOut u
  let f := A.hydroChart
  let l := cocompact ℂ⊓𝓟 H
  have hKA : IsHPHull (fillH (A.halfCut.track 1)) := by
    obtain ⟨hc,h0,hH⟩ := finite_halfCut_properties hA0 hA
    exact Hydro.isHPHull_fillH_track hc.continuousOn h0.le
  have hKB : IsHPHull (fillH (B.halfCut.track 1)) := by
    obtain ⟨hc,h0,hH⟩ := finite_halfCut_properties hB0 hB
    exact Hydro.isHPHull_fillH_track hc.continuousOn h0.le
  obtain ⟨a,ha⟩ := hKA.2.1.subset_ball (0:ℂ)
  obtain ⟨b,hb⟩ := hKB.2.1.subset_ball (0:ℂ)
  let KA := pt '' closedBall (0:ℂ) a
  let KB := pt '' closedBall (0:ℂ) b
  have hKA' : IsCompact KA := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hKB' : IsCompact KB := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hAPole : pole∉KA := by rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  have hBPole : pole∉KB := by rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  have hPPole : P pole=pole := coverOut_pole hu
  have hPc : ContinuousAt P pole := coverOut_continuousAt hu (Ne.symm (OnePoint.coe_ne_infty (0:ℂ)))
  have hPnear : P ⁻¹' KBᶜ∈𝓝 pole := hPc.preimage_mem_nhds (by rw [hPPole]; exact hKB'.isClosed.isOpen_compl.mem_nhds hBPole)
  let O := (KAᶜ∩N)∩P ⁻¹' KBᶜ
  have hOnear : O∈𝓝 pole := inter_mem (inter_mem (hKA'.isClosed.isOpen_compl.mem_nhds hAPole) (hN.mem_nhds hNPole)) hPnear
  have hO (z : ℂ) (hz : z∈H) (hO : pt z∈O) : z∈joinedPhysicalDomain A B u N := by
    have hzA : z∈EA := by
      change z∈A.halfCut.exterior 1
      rw [finite_halfCut_exterior hA0 hA]
      exact ⟨hz,fun h => hO.1.1 ⟨z,ball_subset_closedBall (ha h),rfl⟩⟩
    obtain ⟨v,hv,he⟩ := cover_out_mem_half hu hz
    have hvB : v∈EB := by
      change v∈B.halfCut.exterior 1
      rw [finite_halfCut_exterior hB0 hB]
      exact ⟨hv,fun h => hO.2 ⟨v,ball_subset_closedBall (hb h),he⟩⟩
    exact ⟨⟨hzA,hO.1.2⟩,by change value (coverOut u (pt z))∈EB; rw [←he]; exact hvB⟩
  have hpt : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
    have ht := OnePoint.tendsto_coe_infty (X:=ℂ)
    rwa [Filter.coclosedCompact_eq_cocompact] at ht
  have hfarV := hpt.eventually hOnear
  have hf := finite_halfCut_hydro hA0 hA
  have hpt' : Tendsto pt l (𝓝[closure half] pole) := tendsto_nhdsWithin_iff.2
    ⟨hpt.mono_left inf_le_left,mem_of_superset (mem_inf_of_right (mem_principal_self H)) (fun z hz => subset_closure ⟨z,hz,rfl⟩)⟩
  have hfp : Tendsto (f ∘ pt) l (𝓝 pole) := by
    have ht := (hf.1.2 _ N4_5.pole_mem_closure_half).tendsto.comp hpt'
    rwa [hf.2.1] at ht
  have hfarU := hfp.eventually hOnear
  obtain ⟨T,hT⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hfarV (0:ℂ)
  obtain ⟨D,hD,W,hW,hDW⟩ := mem_inf_iff_superset.1 hfarU
  obtain ⟨S,hS⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hD (0:ℂ)
  let R := max (max T S) 1
  have hR : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨R,hR,fun z hz hnorm => ?_,fun z hz hnorm => ?_⟩
  · apply hO z hz
    exact hT (by rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]; exact ((le_max_left T S).trans (le_max_left _ _)).trans_lt hnorm)
  · have hnear := hDW ⟨hS (by rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]; exact ((le_max_right T S).trans (le_max_left _ _)).trans_lt hnorm),mem_principal.1 hW hz⟩
    obtain ⟨v,hv,he⟩ := hf.1.1.2.2.1.mapsTo (show pt z∈half from ⟨z,hz,rfl⟩)
    have he' : localCoord A.hydroChart z=v := Hydro.localCoord_pt he.symm
    have hvH : v∈H := by rw [finite_halfCut_exterior hA0 hA] at hv; exact hv.1
    exact ⟨hz,by change localCoord A.hydroChart z∈joinedPhysicalDomain A B u N; rw [he']; apply hO v hvH; exact he.symm ▸ hnear⟩

end IGBlueprint.Lib.N59_2
