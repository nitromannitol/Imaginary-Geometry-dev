import IGBlueprint.Lib.N21_1PairCode
import QuantumZipper.Proofs.RS.TransienceCanon

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)
open QuantumZipper.RS (CPath toCPath measurable_toCPath map_toCPath_eq)

/-- All continuous Brownian experiments have the same standard Borel
dyadic path-code law. -/
theorem brownianCodeLaw_eq {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hB' : IsBrownianReal B' P')
    (hm : ∀ t, Measurable (B t)) (hm' : ∀ t, Measurable (B' t))
    (hc : ∀ ω, Continuous (B · ω)) (hc' : ∀ ω, Continuous (B' · ω)) :
    P.map (fun ω => enc (B · ω))=P'.map (fun ω => enc (B' · ω)) := by
  let f (p : CPath) := enc p.1
  have hf : Measurable f := IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_subtype_coe
  have he := map_toCPath_eq hB.toIsPreBrownianReal hB'.toIsPreBrownianReal hm hm' hc hc'
  have hh := congrArg (fun ν : Measure CPath => ν.map f) he
  rw [Measure.map_map hf (measurable_toCPath hm hc),Measure.map_map hf (measurable_toCPath hm' hc')] at hh
  exact hh

end IGBlueprint.Lib.N21_1Pair
