import IGBlueprint.Lib.N2_2Ito3
import InteractingSLE.Spec.Coupling.WholeField3Brown
import InteractingSLE.Spec.Ito.FiltrationBasic
import IGBlueprint.Couplings

/-!
# Node 2.2, item 3: the Brownian motion stopped at a stop

For a Brownian motion `B` of a filtration containing the null sets, modified off a full-measure event
`G` on which its paths are continuous (`noiseOn B G`), and a stopping time `τ` with values in
`[0, ∞]`, the stopped process `B_{t ∧ τ}` is a square integrable martingale whose square has
compensator `t ∧ τ` (`isSqMart_stoppedNoise`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

open InteractingSLE InteractingSLE.WholeField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem untopA_min_coe_toReal (t : ℝ≥0) (x : ℝ≥0∞) :
    (((min (t : WithTop ℝ≥0) x).untopA : ℝ≥0) : ℝ) = (min (t : ℝ≥0∞) x).toReal := by
  have hne : min (t : ℝ≥0∞) x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = min (t : ℝ≥0∞) x := ⟨_, ENNReal.coe_toNNReal hne⟩
  have ha' : (a : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) x := ha
  rw [← ha', ← ha]
  simp only [WithTop.untopA, ENNReal.coe_toReal]
  rfl

/-- **The stopped Brownian motion is a square integrable martingale with compensator `t ∧ τ`.** -/
theorem isSqMart_stoppedNoise [IsProbabilityMeasure P] {𝓔 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal 𝓔 B P)
    (hnull : ∀ t (N : Set Ω), MeasurableSet N → P N = 0 → MeasurableSet[𝓔 t] N) {G : Set Ω}
    (hG : MeasurableSet G) (hG0 : P Gᶜ = 0) (hBc : ∀ ω ∈ G, Continuous (B · ω))
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime 𝓔 τ) :
    IsSqMart 𝓔 P (stoppedProcess (noiseOn B G) τ) (clockA τ) := by
  obtain ⟨h1, h2⟩ := martingale_noiseOn hB hnull hG hG0
  have hm : Martingale (stoppedProcess (noiseOn B G) τ) 𝓔 P :=
    Martingale.stoppedProcess_of_rightContinuous h1
      (fun ω t => (continuous_noiseOn hBc ω).continuousWithinAt) hτ
  have e : (fun t ω => stoppedProcess (noiseOn B G) τ t ω ^ 2 - clockA τ t ω) =
      stoppedProcess (fun t ω => noiseOn B G t ω ^ 2 - (t : ℝ)) τ := by
    funext t ω
    simp only [stoppedProcess, clockA]
    rw [untopA_min_coe_toReal]
  have hsq : Martingale (fun t ω => stoppedProcess (noiseOn B G) τ t ω ^ 2 - clockA τ t ω) 𝓔 P := by
    rw [e]
    exact Martingale.stoppedProcess_of_rightContinuous h2
      (fun ω t => (((continuous_noiseOn hBc ω).pow 2).sub NNReal.continuous_coe).continuousWithinAt) hτ
  refine ⟨hm, hsq, fun t => ?_⟩
  have hτm : Measurable τ := hτ.measurable'
  have hAi : Integrable (clockA τ t) P := integrable_clockA hτm t
  have hXm : AEStronglyMeasurable (stoppedProcess (noiseOn B G) τ t) P :=
    ((hm.stronglyAdapted t).mono (𝓔.le t)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hXm).2 ?_
  have := (hsq.integrable t).add hAi
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp

theorem toNNReal_eq_untopA {x : ℝ≥0∞} (hx : x ≠ ⊤) : x.toNNReal = (x : WithTop ℝ≥0).untopA := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = x := ⟨_, ENNReal.coe_toNNReal hx⟩
  rfl

/-- **The predictable sums of the blueprint are the block-average sums** against the stopped
Brownian motion, on the event where the paths are not modified. -/
theorem predictableSum_eq_predSum {Ω₀ : Type} (p : Ω₀ → ℝ≥0 → ℝ) (B : ℝ≥0 → Ω₀ → ℝ)
    (G : Set Ω₀) (τ : Ω₀ → ℝ≥0∞) (n : ℕ) {ω : Ω₀} (hω : ω ∈ G) :
    IGBlueprint.predictableSum p B τ n ω =
      predSum (stoppedProcess (noiseOn B G) τ) (fun ω t => p ω t.toNNReal) n ω := by
  simp only [IGBlueprint.predictableSum, predSum, elemSum, coef]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : ∀ j : ℕ, B (min (τ ω) (↑((j : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal : ℝ≥0∞)).toNNReal ω =
      stoppedProcess (noiseOn B G) τ (gridT n j) ω := by
    intro j
    have e1 : ((j : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal = gridT n j := by
      apply NNReal.eq
      have := N2_2Avg.grid_nonneg n j
      simp only [N2_2Avg.grid, N2_2Avg.mesh] at this
      rw [Real.coe_toNNReal _ this]
      rfl
    have hne : min (↑(gridT n j) : ℝ≥0∞) (τ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    rw [e1, min_comm, toNNReal_eq_untopA hne]
    simp only [stoppedProcess, noiseOn, hω, ite_true]
    rfl
  rw [hb, hb]
  rfl

end IGBlueprint.Lib.N2_2Ito
