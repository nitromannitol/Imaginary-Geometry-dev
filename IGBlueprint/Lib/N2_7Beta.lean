import IGBlueprint.Lib.N2_7Calc
import QuantumZipper.Proofs.Probability.BMLLN

/-!
# Node 2.7: the two path properties of the Brownian term

For a Brownian motion with continuous measurable paths, almost surely its path
`β u = B u.toNNReal` (real time `u`) is continuous, satisfies `β u / u → 0` (Leo's
`QuantumZipper.BMLLN.ae_tendsto_div_atTop`) and is `≤ 0` at arbitrarily late times
(`N2_7Calc.ae_frequently_nonpos`). These are the hypotheses on `β` of
`N2_7Real.not_tendsto_real`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N2_7Beta

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_beta {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) :
    ∀ᵐ ω ∂P, Continuous (fun u : ℝ => B u.toNNReal ω) ∧
      Tendsto (fun u : ℝ => B u.toNNReal ω / u) atTop (𝓝 0) ∧
      ∀ U : ℝ, ∃ u, U < u ∧ B u.toNNReal ω ≤ 0 := by
  filter_upwards [QuantumZipper.BMLLN.ae_tendsto_div_atTop hB,
    N2_7Calc.ae_frequently_nonpos hB.toIsPreBrownianReal hBc hBm] with ω h1 h2
  refine ⟨(hBc ω).comp continuous_real_toNNReal, ?_, ?_⟩
  · have h3 : Tendsto (fun u : ℝ => ((u.toNNReal : ℝ≥0) : ℝ)⁻¹ * B u.toNNReal ω) atTop (𝓝 0) :=
      h1.comp tendsto_real_toNNReal_atTop
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [Real.coe_toNNReal _ hu, inv_mul_eq_div]
  · intro U
    obtain ⟨t, ht, hBt⟩ := h2 U.toNNReal
    refine ⟨(t : ℝ), lt_of_le_of_lt (Real.le_coe_toNNReal U) (NNReal.coe_lt_coe.2 ht), ?_⟩
    rw [Real.toNNReal_coe]
    exact hBt

end IGBlueprint.Lib.N2_7Beta
