import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1AmbientInitialChartTest
import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1CommonReferenceLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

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
