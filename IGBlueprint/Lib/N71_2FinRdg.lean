import IGBlueprint.Lib.N71_2FinRdf
import IGBlueprint.Lib.N47_2FinAsm

/-!
# Node 71.2: the clock of the branch to an interior target

`ae_inner`: the branch of the field to an interior target has the conformal clock. Node 35.3 is used for the law of this branch.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib

theorem ae_start_angle {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed) : ∀ᵐ r ∂radial q μ a, r.W 0 = a.w := by
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq ha hk
  have : IsProbabilityMeasure P := hP
  rw [← hL]
  apply N21_1Pair.ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [hX.2.2.2.2] with ω hω
  exact (N21_1Pair.radial_initial_state hω (N21_1Pair.codeNoise_zero ω)).1

/-- **The clock of the branch to an interior target.** -/
theorem ae_inner (hTip : TipStep.{0}) {K : ℝ} (hK : 4 < K) {w : Word} {u : ℂ} (hu : u ∈ H) (hG : N33_1Rep.interiorGraph K w u) :
    ∀ᵐ g ∂w.field K, ∃ τ, Par (confV (pt u)) (pt u) (N33_1Rep.interiorTarget K w u g) τ (-Real.log (2 * u.im)) := by
  have hK0 : 0 < K := by linarith
  have hl : (w.circular K u).legal := hG.1
  have hc : -2 < (w.circular K u).total := by rw [hG.2.1]; linarith
  refine N47_2Fin.of_radial (p := fun r => ∃ τ, Par (confV (pt u)) (pt u) (r.path.map (diskToHalf u)) τ (-Real.log (2 * u.im))) hK0 hG ?_
  filter_upwards [ae_radial_tips (μ := 0) hTip hK hl hc, ae_start_angle (μ := 0) hK0 hl.1 (N35_4FinRad.not_killed hK0 hl hc)] with r ⟨h1, h2⟩ h3
  refine rad_par ⟨h1.life, h1.valid, h1.lim, h1.cont⟩ h2 hu (h3.trans ?_)
  show 2 * (u - ((0 : ℝ) : ℂ)).arg = _
  rw [Complex.ofReal_zero, sub_zero]

end IGBlueprint.Lib.N71_2Fin
