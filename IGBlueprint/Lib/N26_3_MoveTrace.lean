import IGBlueprint.Lib.N26_3_Types
import IGBlueprint.Lib.N30_2Trace

/-! 26.3: the finite trace of a translated prefix is compact and connected. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem move_trace {e : PlaneRay} {t : ℝ} (hg : e.geometricTo t) (z : ℂ) :
    ((e.prefixTo t).map (translate z)).finiteTrace = (fun w : ℂ => w + z) '' e.trace t ∧
    IsCompact (e.trace t) ∧ IsPreconnected (e.trace t) := by
  have hF : Continuous (fun s : unitInterval => N30_1PrefixParts.prefixParam e.η 0 t s) :=
    continuousOn_iff_continuous_restrict.1
      (N30_1PrefixParts.continuousOn_prefixParam hg.2.2.1 hg.1)
  have hr : pt '' range (fun s : unitInterval => N30_1PrefixParts.prefixParam e.η 0 t s) =
      pt '' e.trace t := by
    rw [← range_comp]
    exact N30_1PrefixParts.range_prefixRaw hg.2.2.1 hg.1
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have hEq : e.trace t = range (fun s : unitInterval => N30_1PrefixParts.prefixParam e.η 0 t s) :=
    (hinj.image_injective hr).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← N26_1.prefixTo_finiteTrace_eq hg]
    unfold Curve.finiteTrace
    rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z)]
    ext w
    constructor
    · rintro ⟨s, hs, he⟩
      induction s using OnePoint.rec with
      | infty => exact absurd (show (OnePoint.infty : Sph) = pt w from he) (OnePoint.infty_ne_coe w)
      | coe v => exact ⟨v, hs, hinj he⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨pt v, hv, rfl⟩
  · rw [hEq]
    exact isCompact_range hF
  · rw [hEq]
    exact isPreconnected_range hF

end IGBlueprint.Lib.N26_3
