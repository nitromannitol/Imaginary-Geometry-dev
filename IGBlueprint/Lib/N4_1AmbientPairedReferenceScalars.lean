import IGBlueprint.Lib.N4_1AmbientCommonCumulativeMean
import IGBlueprint.Lib.N4_1AmbientReferenceLawExists

/-! For two matched reference normalizations the full-record scalar
limit is common to both actual stage laws, including distinct coincident
mark lists. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InteractingSLE QuantumZipper
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1

theorem ambient_paired_reference_scalars {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y}
    {q : ℝ} {u v : Word} {c : ℝ≥0} (hc : c≠0)
    (hu : u.ordered) (hv : (wdil (√(c:ℝ))⁻¹ v).ordered)
    (hC : ∀ s r,u.cum s r=(wdil (√(c:ℝ))⁻¹ v).cum s r)
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (ξ η : HTest)
    (hpair : ∀ f, against f ξ=against (fun z => f (z/(√(c:ℝ):ℂ))) η)
    (hμν : μ=ν) {j : Y → ℝ}
    (hlim : TendstoInMeasure μ (ambientReferenceSum q u R ξ) atTop j) :
    against (u.mean q) ξ=against (v.mean q) η ∧
      TendstoInMeasure ν (ambientReferenceSum q (wdil (√(c:ℝ))⁻¹ v) R ξ) atTop j := by
  have hc' : 0<√(c:ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))
  refine ⟨ambient_common_cumulative_initial_mean hc' hu hv hC ξ η hpair,?_⟩
  have he : ambientReferenceSum q u R ξ=ambientReferenceSum q (wdil (√(c:ℝ))⁻¹ v) R ξ :=
    funext fun n => ambient_cumulative_reference_sum hu hv hC q R ξ n
  rwa [←hμν,←he]

end IGBlueprint.Lib.N4_1
