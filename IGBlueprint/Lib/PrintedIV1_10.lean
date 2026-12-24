import IGBlueprint.S39Trial
import IGBlueprint.S26Inverse
import IGBlueprint.S35Fusion

/-!
# Imaginary Geometry IV, Theorem 1.10 at kappa = 2: the lines determine the field

Printed: `D` is any domain with harmonically non-trivial boundary, `h` the field on `D` with some
boundary data, `(z_n)` dense, `η_n` the flow line from `z_n` at one angle. The lines determine `h`.

`p6a_thick` is this for a domain in which no component of the sphere complement is a single point,
with any harmonic mean. It follows from node 26.3. Domains with a single point component are not
covered by it.

The divergence of capacities (the first clause) is not printed; it is the step from which the
determination follows. The other direction of the printed sentence, the field determines the
lines, is not in this theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint

/-- Every complement component has more than one point: no bound on the mean. -/
theorem p6a_thick {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m) (hb : thickBoundary U) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, Tendsto (fun i => capacity U
        (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  refine ⟨fun z γ hs => ?_, fun z γ hd => ?_⟩
  · have h1 := Lib.N26_3.proper_sample (b := Background.proper U m) (k := 2)
      ⟨by norm_num, by norm_num⟩ hs.1 hu.2.1 hs.2.2
    obtain ⟨_, hE, _, hae⟩ := h1
    filter_upwards [hae] with x hx
    exact Lib.N26_3.exit_escape (U := U) hu.2.1 hs.2.2.1 hb hE hx
  · have h26 := n26_3 (Background.proper U m) 2 P z θ h γ hd.2.1 hd.2.2
    exact h26.1 (Or.inr ((h26.2 hu.2.1).2 hb))

end IGBlueprint
