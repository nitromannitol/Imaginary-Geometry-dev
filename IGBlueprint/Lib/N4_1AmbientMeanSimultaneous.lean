import IGBlueprint.Lib.N4_1CorrH
import LQGMetric.Field.StandardBorelRange

/-! The countable rational test family determines the whole mean
distribution. Consequently pointwise-in-test almost sure identities
become a simultaneous identity on every ambient test. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set LQGMetric
namespace IGBlueprint.Lib.N4_1

theorem ambient_mean_simultaneous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {M N : Ω → Fld U} {d : Ω → ℂ → ℝ}
    (hInt : ∀ᵐ ω ∂P, LocallyIntegrableOn (d ω) (points U))
    (hmean : ∀ j : CoordJ, ∀ᵐ ω ∂P,
      N ω (comb U j)-M ω (comb U j) = against (d ω) (comb U j)) :
    ∀ᵐ ω ∂P, ∀ φ : Test U, N ω φ-M ω φ = against (d ω) φ := by
  filter_upwards [hInt,ae_all_iff.2 hmean] with ω hi hh
  have he : N ω - M ω = regular U (d ω) := by
    apply (measurableEmbedding_pairJ U).injective
    funext j
    change N ω (comb U j)-M ω (comb U j) = regular U (d ω) (comb U j)
    rw [N25_2.regular_apply hi]
    exact hh j
  intro φ
  have h := congrArg (fun T : Fld U => T φ) he
  change N ω φ-M ω φ = regular U (d ω) φ at h
  rwa [N25_2.regular_apply hi] at h

end IGBlueprint.Lib.N4_1
