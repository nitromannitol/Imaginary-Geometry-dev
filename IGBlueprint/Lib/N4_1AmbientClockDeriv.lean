import IGBlueprint.Lib.N4_1AmbientCanonicalClock
import IGBlueprint.Lib.N4_1AmbientClockTransport

/-! The real extension of the canonical capacity clock has the actual
squared chart derivative on the open protected interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {σ : Ω → ℝ≥0} {D I : ℝ≥0 → Ω → ℝ}
  {s : ℝ≥0 → Ω → ℝ≥0}

theorem ambient_live_clock_deriv
    (hD : ∀ ω, Continuous (D · ω))
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hs : ∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω)
    (ω : Ω) (x : ℝ) (hx : x∈Ioo 0 (σ ω:ℝ)) :
    HasDerivAt (ambientRealClock (s · ω)) (D x.toNNReal ω^2) x := by
  have hv : Continuous (fun u : ℝ => D u.toNNReal ω^2) :=
    ((hD ω).comp continuous_real_toNNReal).pow 2
  have hd := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 x)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [ambientRealClock_nonneg _ hy.1.le,hs ω y.toNNReal (Real.toNNReal_le_iff_le_coe.2 hy.2.le),
    hIe ω y.toNNReal (Real.toNNReal_le_iff_le_coe.2 hy.2.le),Real.coe_toNNReal _ hy.1.le]

end IGBlueprint.Lib.N4_1
