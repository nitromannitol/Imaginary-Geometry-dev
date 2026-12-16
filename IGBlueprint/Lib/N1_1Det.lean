import IGBlueprint.Lib.N1_1Runs

/-!
# Node 1.1, the case `σ = 0`: the law is deterministic

"For `σ = 0`, `X² = x² + 2bt` by zero occupation" (IG.tex 349), and then "since `W = O − X`" the
driver is deterministic (IG.tex 354-355). The stage of a good driven chord is a function of its
driver (the mark `VE` is the force image of `WE`), and the chord is the path of its stage
(`path_stageE`). So a law under which the driver is almost surely one fixed function is a Dirac
mass (`deterministic_of_ae_WE`). If almost surely `(VE − WE)² = x² + 2bt`, the gap is
`√(x² + 2bt)`, the mark is `x + ∫ 2/√(x² + 2bs)` by the mark equation, and the driver is their
difference (`WE_eq_of_sq`, `deterministic_of_sq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

/-- **A law with an almost surely fixed driver is deterministic.** -/
theorem deterministic_of_ae_WE {μ : Measure Curve} [IsProbabilityMeasure μ] {E : Set Curve}
    {w : ℝ≥0 → ℝ}
    (hae : ∀ᵐ c ∂μ, c ∈ E ∧ Good c ∧ IsDrivenCurve (cf c) ∧ capLife (cf c) = ⊤ ∧ WE E c = w) :
    Deterministic μ := by
  haveI : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨c₀, hc₀E, hc₀g, hc₀d, hc₀L, hc₀w⟩ := hae.exists
  have key : ∀ c, (c ∈ E ∧ Good c ∧ IsDrivenCurve (cf c) ∧ capLife (cf c) = ⊤ ∧ WE E c = w) →
      c = c₀ := by
    rintro c ⟨hcE, hg, hd, hL, hw⟩
    have hs : stageE E 0 c = stageE E 0 c₀ := by
      have hv : VE E 0 c = VE E 0 c₀ := by
        funext t
        simp only [VE, hw, hc₀w]
      simp only [stageE, driveE, hv, hw, hc₀w]
    rw [← path_stageE hcE hg hd hL 0, hs, path_stageE hc₀E hc₀g hc₀d hc₀L 0]
  refine ⟨c₀, ?_⟩
  have h : (id : Curve → Curve) =ᵐ[μ] fun _ => c₀ := hae.mono fun c hc => key c hc
  rw [← Measure.map_id (μ := μ), Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

/-- **The driver of a good chord whose gap squared is affine.** -/
theorem WE_eq_of_sq {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hg : Good c)
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) {x b : ℝ} (hx : 0 ≤ x)
    (hsq : ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * b * (t : ℝ)) :
    WE E c = fun t : ℝ≥0 => x + (∫ s in (0 : ℝ)..(t : ℝ),
      2 / Real.sqrt (x ^ 2 + 2 * b * ((s.toNNReal : ℝ≥0) : ℝ))) -
        Real.sqrt (x ^ 2 + 2 * b * (t : ℝ)) := by
  obtain ⟨-, -, hle, -, hveq, -⟩ := mark_fields_stageE hcE hg hd hL hx (E := E)
  have hX : ∀ u : ℝ≥0, VE E x c u - WE E c u = Real.sqrt (x ^ 2 + 2 * b * (u : ℝ)) := fun u => by
    rw [← hsq u, Real.sqrt_sq (sub_nonneg.2 (hle u))]
  funext t
  have hv := hveq t
  simp only [hX] at hv
  have := hX t
  linarith

/-- **`σ = 0`: an almost surely affine squared gap makes the law deterministic.** -/
theorem deterministic_of_sq {μ : Measure Curve} [IsProbabilityMeasure μ] {E : Set Curve}
    {x b : ℝ} (hx : 0 ≤ x)
    (hae : ∀ᵐ c ∂μ, c ∈ E ∧ Good c ∧ IsDrivenCurve (cf c) ∧ capLife (cf c) = ⊤ ∧
      ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * b * (t : ℝ)) :
    Deterministic μ :=
  deterministic_of_ae_WE (hae.mono fun c ⟨hcE, hg, hd, hL, hsq⟩ =>
    ⟨hcE, hg, hd, hL, WE_eq_of_sq hcE hg hd hL hx hsq⟩)

end IGBlueprint.Lib.N1_1
