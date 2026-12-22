import IGBlueprint.Lib.N39_4FinPow
import IGBlueprint.Lib.N39_4FinPth
import IGBlueprint.Lib.N39_4FinMns
import IGBlueprint.Lib.N39_4FinAsm

/-!
# Node 39.4: bounded-domain inverse at two

`n39_4`: in a bounded domain with a bounded mean the capacities of the ordinary ray at `k = 2` diverge, and a dense family of rays
determines the field. The steps are `entryStep`, `pathStep`, `meanStep`, `geoStep`; the assembly is `n39_4_of_steps`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint

/-- **Bounded-domain inverse at two.** -/
theorem n39_4 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hb : Bornology.IsBounded (points U)) (hu : properMean U m)
    (hm : ∃ C, ∀ z ∈ points U, |m z| ≤ C) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, Tendsto (fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop) ∧
    ∀ z γ, denseRays P m 2 θ z h γ → Recovers P (fun x => geometries U z (γ x)) h :=
  n39_4_of_steps entryStep pathStep meanStep geoStep P U m θ h hb hu hm

end IGBlueprint.Lib.N39_4Fin
