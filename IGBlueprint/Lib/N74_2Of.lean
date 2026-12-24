import IGBlueprint.S74ReversalData
import IGBlueprint.S77Ordered
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology

/-!
# Node 74.2 from node 74.0

The reversal of the whole-plane trace for `0 < q < 4` and `avoid q ≤ ρ`. It is the diagonal case
`d = r / 2`, `r = (ρ + 2) * lam q`, `β = -μ * √q` of the ordered pair of node 74.0, which covers
every such `(q, ρ, μ)`. The only input is the statement of `n74_0`, which is not proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N74_2

theorem n74_2_of (h74_0 : type_of% @IGBlueprint.n74_0) (q ρ μ : ℝ) (hq : 0 < q ∧ q < 4)
    (hρ : avoid q ≤ ρ) : ordinaryReverse q ρ μ := by
  have hρ2 : 0 < ρ + 2 := by
    unfold avoid at hρ
    linarith [hq.1]
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq.1
  have hl : 0 < lam q := by
    unfold lam
    exact div_pos Real.pi_pos hsq
  let p : PairParameters := ⟨q, (ρ + 2) * lam q, (ρ + 2) * lam q / 2⟩
  have hr : 0 < (ρ + 2) * lam q := mul_pos hρ2 hl
  have hp : p.good := ⟨hq, half_pos hr, half_lt_self hr⟩
  have hpρ : p.ρ = ρ := by
    simp only [PairParameters.ρ, PairParameters.left, PairParameters.right, p]
    field_simp
    ring
  have h := h74_0 p hp (-μ * Real.sqrt q)
  have e1 : -(-μ * Real.sqrt q) / Real.sqrt p.q = μ := by
    change -(-μ * Real.sqrt q) / Real.sqrt q = μ
    field_simp
  have e2 : (-μ * Real.sqrt q) / Real.sqrt p.q = -μ := by
    change (-μ * Real.sqrt q) / Real.sqrt q = -μ
    field_simp
  simp only [e1, e2, hpρ] at h
  change Coupling (canonicalPair p (-μ * Real.sqrt q)) (wpTrace q ρ μ) (wpTrace q ρ μ) ∧
    (canonicalPair p (-μ * Real.sqrt q)).map swapReversed =
      canonicalPair p (-μ * Real.sqrt q) ∧
    (wpTrace q ρ μ).map conjugateCurve = wpTrace q ρ (-μ) at h
  obtain ⟨hc, hs, hconj⟩ := h
  have hI : Measurable invertedReverse :=
    ((N17_2Chart.continuous_mapCurve SphereTopology.continuous_invert).comp
      N17_2Rev.continuous_rev).measurable
  have hstar : Continuous (atInfinity (star : ℂ → ℂ)) :=
    (Complex.conjCLE.toHomeomorph.onePointCongr).continuous
  have hC : Measurable conjugateCurve := (N17_2Chart.continuous_mapCurve hstar).measurable
  have hsw : Measurable swapReversed :=
    (hI.comp measurable_snd).prodMk (hI.comp measurable_fst)
  have h1 : (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ := by
    have e : ((canonicalPair p (-μ * Real.sqrt q)).map swapReversed).map Prod.fst =
        ((canonicalPair p (-μ * Real.sqrt q)).map Prod.snd).map invertedReverse := by
      rw [Measure.map_map measurable_fst hsw, Measure.map_map hI measurable_snd]
      rfl
    rw [hs, hc.1, hc.2] at e
    exact e.symm
  refine ⟨h1, ?_⟩
  rw [← Measure.map_map hC hI, h1]
  exact hconj

end IGBlueprint.Lib.N74_2
