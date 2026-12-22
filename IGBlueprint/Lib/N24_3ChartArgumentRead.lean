import IGBlueprint.Lib.N24_3Chart
import IGBlueprint.Lib.N24_3ActualMarkedRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- A prescribed continuous inverse derivative lift on the target
chart has a total Borel extension. Only points in the physical
chart are used by the actual regular argument. -/
def totalChartArgument (c : InteriorChart) : ℂ→ℝ :=
  (points c.V).piecewise c.a (fun _=>0)

theorem totalChartArgument_eq (c : InteriorChart) {z : ℂ} (hz : z∈points c.V) :
    totalChartArgument c z=c.a z := by simp [totalChartArgument,hz]

theorem measurable_totalChartArgument {c : InteriorChart} (hc : c.good) :
    Measurable (totalChartArgument c) :=
  hc.2.2.2.2.2.2.1.measurable_piecewise continuousOn_const c.V.isOpen.measurableSet

/-- The frozen inverse lift is exactly the argument of the inverse
forward derivative at each physical chart point. -/
theorem chart_argument_inverse_deriv {c : InteriorChart} (hc : c.good)
    {x : ℂ} (hx : x∈points c.U) :
    ArgOf (totalChartArgument c (c.f x)) (deriv c.f x)⁻¹ := by
  obtain ⟨hf,hg⟩ := chart_bijections hc
  have hfx := hf.2.mapsTo hx
  have hfd := hf.1.differentiableAt (c.U.isOpen.mem_nhds hx)
  have hgd := hg.1.differentiableAt (c.V.isOpen.mem_nhds hfx)
  have hcomp := hgd.hasDerivAt.comp x hfd.hasDerivAt
  have he : (fun z=>c.g (c.f z))=ᶠ[𝓝 x] id := by
    filter_upwards [c.U.isOpen.mem_nhds hx] with z hz
    exact hc.2.2.2.2.2.1.1 hz
  have hprod : deriv c.g (c.f x)*deriv c.f x=1 :=
    (hcomp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id x)
  have hn : deriv c.f x≠0 := by intro h;rw [h,mul_zero] at hprod;exact zero_ne_one hprod
  have hgder : deriv c.g (c.f x)=(deriv c.f x)⁻¹ := by
    rw [←one_div]
    apply (eq_div_iff hn).2
    exact hprod
  rw [totalChartArgument_eq c hfx,←hgder]
  exact hc.2.2.2.2.2.2.2 _ hfx

end IGBlueprint.Lib.N24_3
