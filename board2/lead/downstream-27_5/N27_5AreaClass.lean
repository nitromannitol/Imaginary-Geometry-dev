import IGBlueprint.Lib.N27_5RecruitmentTransfer
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The recruitment seed measure is a finite probability with exactly
the planar Lebesgue null sets. On a conformal chart, both changes
of coordinates preserve that area class on the corresponding
open regions. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5AreaClass

/-- A single probability measure equivalent to planar area. -/
theorem exists_area_probability :
    ∃ ν : Measure ℂ,IsProbabilityMeasure ν ∧
      (volume : Measure ℂ)≪ν ∧ ν≪volume := by
  obtain ⟨μ,hμ,hAC,hAC'⟩ := Measure.exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℂ)
  letI := hμ
  have h0 : μ univ≠0 := by
    intro h
    have hz : (volume : Measure ℂ) univ=0 := hAC h
    exact (Measure.measure_univ_ne_zero.2 (NeZero.ne (volume : Measure ℂ))) hz
  let ν := (μ univ)⁻¹ • μ
  have hpos : (μ univ)⁻¹≠0 := ENNReal.inv_ne_zero.2 (measure_ne_top μ univ)
  refine ⟨ν,⟨?_⟩,?_,?_⟩
  · change ((μ univ)⁻¹ • μ) univ=1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)]
  · intro S hS
    apply hAC
    change ((μ univ)⁻¹ • μ) S=0 at hS
    rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hS
    exact hS.resolve_left hpos
  · intro S hS
    change ((μ univ)⁻¹ • μ) S=0
    rw [Measure.smul_apply,smul_eq_mul,hAC' hS,mul_zero]

/-- A Borel chart which has a differentiable inverse on its target
window pushes the area-class measure restricted to the source
window to a measure dominated by the same area-class measure. -/
theorem map_restrict_area_ac {ν : Measure ℂ} (hν : ν≪volume)
    (hν' : (volume : Measure ℂ)≪ν) {D E : Window} {f g : ℂ→ℂ}
    (hf : Measurable f) (hMap : MapsTo f (points D) (points E))
    (hInv : LeftInvOn g f (points D)) (hg : DifferentiableOn ℂ g (points E)) :
    (ν.restrict (points D)).map f≪ν := by
  intro S hS
  let T := toMeasurable ν S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : ν T=0 := (measure_toMeasurable _ _).trans hS
  have hArea : (volume : Measure ℂ) (T∩points E)=0 :=
    measure_mono_null inter_subset_left (hν' hT0)
  have hImg : (volume : Measure ℂ) (g '' (T∩points E))=0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume ((hg.restrictScalars ℝ).mono inter_subset_right) hArea
  apply measure_mono_null (subset_toMeasurable _ _)
  rw [Measure.map_apply hf hT,Measure.restrict_apply (hf hT)]
  apply hν
  apply measure_mono_null _ hImg
  rintro w ⟨hw,hwD⟩
  exact ⟨f w,⟨hw,hMap hwD⟩,hInv hwD⟩

/-- The generic area-positive transfer theorem for a conformal chart,
allowing the witnessing target exit index to vary with the seed. -/
theorem chart_positive_area_transfer {ν : Measure ℂ} (hν : ν≪volume)
    (hν' : (volume : Measure ℂ)≪ν) {D E : Window} {f g : ℂ→ℂ}
    (hf : Measurable f) (hMap : MapsTo f (points D) (points E))
    (hInv : LeftInvOn g f (points D)) (hg : DifferentiableOn ℂ g (points E))
    (p q : ℕ→ℂ→ℝ≥0∞)
    (hPoint : ∀ᵐ z∂ν.restrict (points D),∀ i,0<p i z→∃ j,0<q j (f z))
    (hpos : ∃ i,0<(ν.restrict (points D)) {z | 0<p i z}) :
    ∃ j,0<ν {z | 0<q j z} :=
  N27_5RecruitmentTransfer.positive_seed_area_transfer hf
    (map_restrict_area_ac hν hν' hf hMap hInv hg) p q hPoint hpos

end IGBlueprint.Lib.N27_5AreaClass

#print axioms IGBlueprint.Lib.N27_5AreaClass.exists_area_probability
#print axioms IGBlueprint.Lib.N27_5AreaClass.map_restrict_area_ac
#print axioms IGBlueprint.Lib.N27_5AreaClass.chart_positive_area_transfer
