import InteractingSLE.Spec.Sec7.PhaseSel2
import InteractingSLE.Spec.Supplement.FlowLocal
import InteractingSLE.Spec.Coupling.CouplingThrough
import InteractingSLE.Spec.Coupling.SafeEnergy
import IGBlueprint.Lib.N2_3Couple

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
namespace IGBlueprint.Lib.N62_4
open InteractingSLE QuantumZipper

/-- The two harmonic extensions of finite step data that agree off the
union of their marked sets agree throughout the actual upper half-plane. -/
theorem bhe_eq_of_same_steps {b b' : ℝ → ℝ} {J J' : Set ℝ} (hJ : J.Finite) (hJ' : J'.Finite)
    (hb : EqOn b b' (J∪J')ᶜ) {u u' : ℂ → ℝ}
    (hu : IsBoundedHarmonicExtension b J u) (hu' : IsBoundedHarmonicExtension b' J' u') :
    EqOn u' u H := by
  have h₁ := RLC.isBoundedHarmonicExtension_mono (S' := J∪J') hu subset_union_left
  have h₂ := RLC.isBoundedHarmonicExtension_mono (S' := J∪J') hu' subset_union_right
  exact Impl.eqOn_of_isBoundedHarmonicExtension (hJ.union hJ') h₁
    (Sec7.PhaseSel.isBoundedHarmonicExtension_congr_data h₂ fun x hx=>(hb hx).symm)

/-- The distributional harmonic mean tests depend only on the actual
upper-half-plane values. -/
theorem integral_bhe_eq {u u' : ℂ → ℝ} (he : EqOn u' u H)
    (φ : LQGMetric.TestOn upperHalfPlaneOpens) : ∫ z,u' z*φ z = ∫ z,u z*φ z := by
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z∈tsupport (φ : ℂ → ℝ)
  · rw [he (Coupling.tsupport_subset_H φ hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- A stopped field mean with support disjoint from the actual hull is
also determined by the upper-half-plane extension values. -/
theorem integral_stopped_bhe_eq {k : ℝ} {u u' : ℂ → ℝ} (he : EqOn u' u H)
    {W : ℝ → ℝ} {T : ℝ} (hT : 0≤T) (hW : ContinuousOn W (Icc 0 T))
    (φ : LQGMetric.TestOn upperHalfPlaneOpens) (hdis : Disjoint (tsupport (φ : ℂ → ℝ)) (fwdHull W T)) :
    ∫ z,couplingMean k W T u' z*φ z = ∫ z,couplingMean k W T u z*φ z := by
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z∈tsupport (φ : ℂ → ℝ)
  · have hh := WFS.fwdMap_mem_H_of_notMem hT hW (Coupling.tsupport_subset_H φ hz)
      (fun hk=>disjoint_left.1 hdis hz hk)
    simp only [couplingMean,he hh]
  · simp [image_eq_zero_of_notMem_tsupport hz]

end IGBlueprint.Lib.N62_4
