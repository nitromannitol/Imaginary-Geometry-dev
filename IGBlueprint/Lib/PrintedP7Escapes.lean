import IGBlueprint.Lib.PrintedP7M0
import IGBlueprint.Lib.P4R1DThin
import IGBlueprint.Lib.N30_2Around

/-!
# IG IV, Theorem 1.8: lines in a legal run leave every compact subset of the window

`escapes_of_legal`: each line, moved to start at 0, has the law `maximal`, and under this law it leaves every compact
subset of a proper window (`n37_1`). It is used in `PrintedP7`, `PrintedP7Outer` and `PrintedP11`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint

/-- In a legal run the lines leave every compact subset of a proper window. -/
theorem escapes_of_legal {Ω : Type} [MeasurableSpace Ω] {n m : ℕ} {d : Survey n} (P : Measure Ω)
    (r : SurveyRun d m Ω) (hr : r.legal P) : r.escapes P := by
  by_cases hU : d.b.U = ⊤
  · exact Or.inl hU
  · obtain ⟨⟨hp, hq, ho, hF⟩, -⟩ := hr
    have hV := IGBlueprint.Lib.N30_2Around.hprop_of_samples d ⟨hp, hq, ho, hF⟩ hU
    have key : ∀ᵐ x ∂P, ∀ i, Ray.escapes d.b.U (d.z i) (r.γ x i) := by
      refine ae_all_iff.2 fun i => ?_
      have h1 := IGBlueprint.Lib.N37_1Fin.n37_1 d.p (around d.b.U (d.z i)) _ ⟨hp.1, hq⟩ hp (hV i)
      obtain ⟨-, -, hs⟩ := hF.2.2.2.1 i
      have hs' : HasLawOn P (fun x => (r.γ x i, moveField (around d.b.U (d.z i)) (d.z i) (d.θ i * d.p.σ) (r.h x)))
          (IGBlueprint.maximal d.p (around d.b.U (d.z i)) fun w => d.b.m (w + d.z i) + d.θ i * d.p.σ) :=
        (ite_eq_right hU).mp hs
      rw [← hs'.2] at h1
      exact (ae_of_ae_map hs'.1 h1).mono fun x hx => IGBlueprint.Lib.P4R1D.escapes_of_translated hx
    exact Or.inr (key.mono fun x hx j _ => hx _)

end IGBlueprint.PrintedIV
