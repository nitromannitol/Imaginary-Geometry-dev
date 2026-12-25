import IGBlueprint.S76QuantumData
import Mathlib
import MoT.SrfRad

/-! # Definitions and lemmas for `Anc_3_text2` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- Two-sided Brownian motion of variance rate `v`, zero at zero. -/
def twoBM (v : ℝ) (b : TwoSided) (x : ℝ) : ℝ := √v * (if 0 ≤ x then b.1 x.toNNReal else b.2.1 0 (-x).toNNReal)

/-- `a` is a family of independent stationary Ornstein-Uhlenbeck processes with `E a_i(s) a_i(t) = v_i e^{-n_i |s-t|}`. -/
structure IsOUFamily {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω) (v n : ι → ℝ) (a : ι → Ω → C(ℝ, ℝ)) : Prop where
  meas : ∀ i, Measurable (a i)
  gauss : ∀ i, IsGaussianProcess (fun (t : ℝ) ω => a i ω t) P
  mean : ∀ i t, ∫ ω, a i ω t ∂P = 0
  cov : ∀ i s t, cov[fun ω => a i ω s, fun ω => a i ω t; P] = v i * Real.exp (-(n i) * |s - t|)
  indep : iIndepFun a P

/-- The field reflected in the imaginary axis: `h(-z̄)`. On the strip this is `y ↦ π - y`, which interchanges the banks. -/
def flipFld (h : HField) : HField := Classical.epsilon fun k => ∀ φ : HTest, k φ = h (asTest hWin fun z => φ (-star z))

end MoT.Anc
