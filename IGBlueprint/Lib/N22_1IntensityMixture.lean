import IGBlueprint.Lib.N22_1MeasureCore

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Integrating a measurable family of laws equivalent to one reference
preserves that equivalence even with a sigma-finite mixing intensity. -/
theorem equivalent_intensity_mixture {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [SigmaFinite μ] {ν : Measure Y} [SigmaFinite ν] (hν : ν≠0)
    {R : Measure Z} {S : X×Y→Z} (hS : Measurable S)
    (h : ∀ y,Equivalent (μ.map fun x=>S (x,y)) R) :
    Equivalent ((μ.prod ν).map S) R := by
  have hs (y : Y) : Measurable (fun x=>S (x,y)) := hS.comp measurable_prodMk_right
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0=>?_
    rw [Measure.map_apply hS hA,Measure.prod_apply_symm (hS hA)]
    have hz (y : Y) : μ ((fun x=>(x,y)) ⁻¹' (S ⁻¹' A))=0 := by
      have hh := (h y).1 h0
      rwa [Measure.map_apply (hs y) hA] at hh
    simp [hz]
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0=>?_
    rw [Measure.map_apply hS hA,Measure.prod_apply_symm (hS hA),
      lintegral_eq_zero_iff (measurable_measure_prodMk_right (hS hA))] at h0
    letI : NeZero ν := ⟨hν⟩
    obtain ⟨y,hy⟩ := h0.exists
    apply (h y).2
    rw [Measure.map_apply (hs y) hA]
    exact hy

end IGBlueprint.Lib.N22_1
