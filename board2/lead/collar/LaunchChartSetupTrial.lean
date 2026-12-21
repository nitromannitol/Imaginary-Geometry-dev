import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1AmbientInitialLift
import IGBlueprint.Lib.N4_1AmbientTestPush
import IGBlueprint.Lib.N4_1ProtectedChartInitial
import IGBlueprint.Lib.N4_1RecordControlVector
import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1CommonReferenceLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem ambient_initial_chart_test_data {W : ℝ≥0 → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ}
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath W) T a l r K (mapOut K)) (hK : IsHPHull K) :
    let J := H∩(Sec7.targetChange a) ⁻¹' Kᶜ
    let ψ := fun z => mapOut K (Sec7.targetChange a z)-(recordImageValue a K (fun _ => 0) 0:ℂ)
    IsOpen J ∧ DifferentiableOn ℂ ψ J ∧ InjOn ψ J ∧ MapsTo ψ J H ∧
      (∀ z∈J, deriv ψ z≠0) ∧ EqOn ψ (targetInitialChart a (mapOut K)) J := by
  intro J ψ
  have hφ := ConformalImage.isMapOut_mapOut hK
  have hψ := targetChange_conformal p.pull.pos
  have hJe : J=H∩(Sec7.targetChange a) ⁻¹' (H\K) := by
    ext z
    exact ⟨fun h => ⟨h.1,hψ.2.mapsTo h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hJo : IsOpen J := by
    rw [hJe]
    exact hψ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hK.isOpen
  have hψJ : IsConformalBijection (Sec7.targetChange a) J (H\K) := by
    refine ⟨hψ.1.mono inter_subset_left,⟨fun z hz => ⟨hψ.2.mapsTo hz.1,hz.2⟩,hψ.2.injOn.mono inter_subset_left,?_⟩⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hψ.2.surjOn hy.1
    exact ⟨z,⟨hz,hy.2⟩,rfl⟩
  have hF : IsConformalBijection (mapOut K ∘ Sec7.targetChange a) J H := isConformalBijection_comp hφ.1 hψJ
  have hd : DifferentiableOn ℂ ψ J := hF.1.sub_const _
  have hi : InjOn ψ J := by
    intro z hz w hw he
    apply hF.2.injOn hz hw
    change mapOut K (Sec7.targetChange a z)-(recordImageValue a K (fun _ => 0) 0:ℂ)=
      mapOut K (Sec7.targetChange a w)-(recordImageValue a K (fun _ => 0) 0:ℂ) at he
    change mapOut K (Sec7.targetChange a z)=mapOut K (Sec7.targetChange a w)
    linear_combination he
  have hH : MapsTo ψ J H := by
    intro z hz
    change 0<(mapOut K (Sec7.targetChange a z)-(recordImageValue a K (fun _ => 0) 0:ℂ)).im
    simpa only [sub_im,ofReal_im,sub_zero] using (show 0<(mapOut K (Sec7.targetChange a z)).im from hF.2.mapsTo hz)
  have hcenter : recordImageValue a K (fun _ => 0) 0=(reflectMapOut (mapOut K) 0).re := by
    unfold recordImageValue
    rw [←canonicalChart_at_zero hW0]
    have he := p.initial_value (hW.comp continuous_real_toNNReal) hK (show (0:ℝ)≠a from p.pull.pos.ne)
    simpa only [Ito.rpath,Function.comp_apply,Real.toNNReal_coe,ofReal_zero,Sec7.targetChangeReal,zero_div] using congrArg Complex.re he
  refine ⟨hJo,hd,hi,hH,fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hJo hd hi hz,?_⟩
  intro z hz
  unfold ψ targetInitialChart
  rw [hcenter,reflectMapOut_of_pos _ (hψ.2.mapsTo hz.1)]

/-- The common chart geometry for a launch is determined by its initial
cap and the calibrated left anchor, using any genuine protected record. -/
theorem launch_initial_record_chart {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    {a : Stage} (hag : a.generated) (hW : Continuous a.W) (ha0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hcap : ∀ t∈Icc 0 T,a.η t∈launchClosedCap N A) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange (A.wall x) z)-(recordImageValue (A.wall x) K (fun _ => 0) 0:ℂ)
    IsOpen J ∧ DifferentiableOn ℂ ψ J ∧ InjOn ψ J ∧ MapsTo ψ J H ∧
      (∀ z∈J,deriv ψ z≠0) ∧ EqOn ψ (targetInitialChart (A.wall x) φ) J ∧
      MapsTo (localCoord A.embed) (points N.outer.inside) J ∧
      ∃ α : ℂ → ℝ, Lift J (φ ∘ Sec7.targetChange (A.wall x)) α ∧
        Tendsto α (𝓝[H] (A.wall L:ℂ)) (𝓝 0) := by
  intro K φ J ψ
  have hK : IsHPHull K := launch_target_outer_hull hN hA hx
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨hpa,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨p⟩ := generated_record_protection hN hA hx hL hLi hRi hRx hag hW ha0 hT hTl hcap hφ
  obtain ⟨hJo,hd,hi,hH,hnd,hEq⟩ := ambient_initial_chart_test_data hW ha0 p hK
  have hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J := by
    intro z hz
    exact ⟨(embed_pt hA hz).2,fun he => he.2 ⟨_,⟨z,hz,rfl⟩,rfl⟩⟩
  obtain ⟨α,hα,hαlim⟩ := p.ambient_initial_lift (hW.comp continuous_real_toNNReal)
    (by simpa using ha0) hl hr hra hK hφ
  exact ⟨hJo,hd,hi,hH,hnd,hEq,hJ,α,hα,hαlim⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_initial_record_chart
