import IGBlueprint.Lib.N3_2ZhanPositiveIto
import InteractingSLE.Spec.ZhanGT4.A1PatchStair

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4

/-- The actual stopped logarithm yields a martingale on the original
Brownian space, including the entrance time. -/
theorem intermediate_martingale_of_positiveIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {B θ : ℝ≥0→Ω→ℝ} (hB : IsFilteredPreBrownian B 𝓕 P)
    (hθ : IsStronglyProgressive 𝓕 θ) {C : ℝ} (hb : ∀ u ω,|θ u ω|≤C)
    (hr : Girsanov.IsRiemannRegular P θ) {M : Ω→ℝ→ℝ} {S : Ω→ℝ≥0}
    (hc : ∀ ω,ContinuousOn (M ω) (Icc 0 (S ω)))
    (hi : IntermediatePositiveLogIto P 𝓕 B θ M S)
    (hm : StronglyAdapted 𝓕 (fun t ω=>Real.exp (M ω (min (t:ℝ) (S ω))-M ω 0))) :
    Martingale (fun t ω=>Real.exp (M ω (min (t:ℝ) (S ω))-M ω 0)) 𝓕 P := by
  haveI : IsFilteredPreBrownian B 𝓕 P := hB
  apply (Girsanov.martingale_doleansDensity (B:=B) hθ hb hr).congr hm
  intro t
  filter_upwards [intermediate_log_doleans_ae_of_positiveIto hB hθ hb hr hc hi t] with ω hw
  exact (congrArg Real.exp hw).symm

end IGBlueprint.Lib.N3_2
