import IGBlueprint.Lib.P6bFinal
import IGBlueprint.Lib.P6bSame
import IGBlueprint.Lib.P6bOrder

/-! Imaginary Geometry IV, Theorem 1.10 at kappa = 2, compact complement: the lines from a dense
sequence determine the field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib

/-- The lines from a dense sequence determine the field on a domain with compact complement. -/
theorem p6b {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m)
    (hK : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U)
    (hc : ∀ A, IsComp (onSphere U)ᶜ A → pole ∉ A → A.Nontrivial)
    (hm : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U → |m v| ≤ C) :
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h :=
  have h2 := growthStmt domainStmt
  p6b_of (sameStmt domainStmt h2 (orderStmt domainStmt h2) (stayStmt domainStmt h2))
    P U m θ h hu hK hc hm

end IGBlueprint.Lib.P6b
