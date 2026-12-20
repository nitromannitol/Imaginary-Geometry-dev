import IGBlueprint.Lib.N59_2SlitFree
import IGBlueprint.Lib.N59_2HydroLift
import IGBlueprint.Lib.N59_2FreeRayOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

/-- At a real chart access whose physical point is on either untouched
ray, the normalized inverse hydro argument has literal limit zero. -/
theorem slit_hydroArg_free_zero {A : Curve} (hA : A.Simple) (h0 : A.start=pt 0)
    (hopen : A.openTrace⊆half) (hfin : A.finish∈half) {x r : ℝ}
    (hr : r≠0) (he : A.hydroChart (realPt x)=realPt r) :
    Tendsto A.hydroArg (𝓝[H] (x:ℂ)) (𝓝 0) := by
  have htrace := simple_slit_trace h0 hopen hfin
  have hstart : ∃ x : ℝ,A.start=realPt x := ⟨0,h0⟩
  obtain ⟨hc,h0',him⟩ := finite_halfCut_properties hstart htrace
  have hK : IsHPHull (fillH (A.halfCut.track 1)) := Hydro.isHPHull_fillH_track hc.continuousOn h0'.le
  have hE := finite_halfCut_exterior hstart htrace
  have hg := finite_halfCut_mapOut hstart htrace
  have hf := finite_halfCut_hydro hstart htrace
  obtain ⟨hα,hlim⟩ := finite_halfCut_arg hstart htrace
  rw [hE] at hα hlim
  have hlim' : Tendsto (A.halfCut.argDeriv 1) (𝓝[H] (r:ℂ)) (𝓝 0) := by
    rcases lt_or_gt_of_ne hr with hr'|hr'
    · apply free_ray_argument_zero hK hg hα hlim (J:=Iio 0) isPreconnected_Iio
      · intro y hy
        exact simple_slit_free_nonzero hA h0 hopen hfin (ne_of_lt hy)
      · intro B
        refine ⟨-(|B|+1),by change -( |B|+1)<0; have := abs_nonneg B; linarith,?_⟩
        rw [abs_of_neg (by have := abs_nonneg B; linarith),neg_neg]
        linarith [le_abs_self B]
      · exact hr'
    · apply free_ray_argument_zero hK hg hα hlim (J:=Ioi 0) isPreconnected_Ioi
      · intro y hy
        exact simple_slit_free_nonzero hA h0 hopen hfin (ne_of_gt hy)
      · intro B
        refine ⟨|B|+1,by change 0 < |B|+1; have := abs_nonneg B; linarith,?_⟩
        rw [abs_of_pos (by have := abs_nonneg B; linarith)]
        linarith [le_abs_self B]
      · exact hr'
  have hmem : ∀ᶠ z in 𝓝[H] (x:ℂ),z∈H := self_mem_nhdsWithin
  have hpt : Tendsto pt (𝓝[H] (x:ℂ)) (𝓝[closure half] (realPt x)) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨N1_1.continuous_pt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hmem.mono (fun z hz => subset_closure ⟨z,hz,rfl⟩)⟩
  have hfcont := (hf.1.2 _ (N4_5B.realPt_mem_frontier x).1).tendsto.comp hpt
  rw [he] at hfcont
  have hcval := (N4_5.continuousAt_value (p:=realPt r) (by simp [realPt,pt,pole])).tendsto.comp hfcont
  have hfH : Tendsto (localCoord A.hydroChart) (𝓝[H] (x:ℂ)) (𝓝[H] (r:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hcval,?_⟩
    have hfm := (Hydro.isConformalBijection_localCoord hf.1.1).2.mapsTo
    exact hmem.mono (fun z hz => (hfm hz).1)
  have h := (hlim'.comp hfH).neg
  change Tendsto (fun z => -A.halfCut.argDeriv 1 (localCoord A.hydroChart z)) (𝓝[H] (x:ℂ)) (𝓝 0)
  simpa only [neg_zero,Function.comp_apply] using h

end IGBlueprint.Lib.N59_2
