import IGBlueprint.AnnularTrial
import IGBlueprint.Lib.N39_2FinTop
import IGBlueprint.Lib.N39_3Fin
import IGBlueprint.Lib.N39_4Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 39.2. The good event may thin the geometric event using
the law of the stopped union and seed. -/
theorem n39_2 (θ : ℝ) :
    ∃ d : AnnularTrial, d.setup θ ∧ d.onePoint := by
  exact Lib.N39_2Fin.n39_2 θ

/-- 39.3. Uniformity in the obstacle and the shift. The norm
is dual to the Dirichlet Green covariance on the full annulus. -/
theorem n39_3 (θ : ℝ) (d : AnnularTrial) (hd : d.setup θ) (h : d.onePoint) :
    d.stable := by
  exact Lib.N39_3Fin.n39_3 θ d hd h

/-- 39.4. Divergence on individual rays. The compact exit list
is cofinal, hence any increasing exhaustion gives the same result. -/
theorem n39_4 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hb : Bornology.IsBounded (points U)) (hu : properMean U m)
    (hm : ∃ C, ∀ z ∈ points U, |m z| ≤ C) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, Tendsto (fun i => capacity U
        (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  exact Lib.N39_4Fin.n39_4 P U m θ h hb hu hm

end IGBlueprint
