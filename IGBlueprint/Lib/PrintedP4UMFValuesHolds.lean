import IGBlueprint.Lib.PrintedP4UMFValues
import IGBlueprint.Lib.PrintedP4WholeInputs
import IGBlueprint.Lib.N6_3Line

/-! The values of the mean on whole lines. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

theorem unionValuesWhole_holds : UnionValuesWhole := by
  intro Ω G mΩ p q N P _ hGm k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w _ _ hσζ hrec hG M hharm hmean
  have key := union_values_full G P hGm k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    (fun i ω => completedTrace (η i ω) (ζ i ω)) (fun i => IGBlueprint.Lib.N6_3Line.aemeasurable_completed hk.1 (hη i))
    (fun _ => ae_of_all _ fun _ => rfl) ξ σ ρ w hσζ hrec hG M hharm hmean
  filter_upwards [key] with ω hω j i hij hw A r hr
  exact hω.1 j i hij r hr fun hf => by simp [hw] at hf

end IGBlueprint.PrintedIV
