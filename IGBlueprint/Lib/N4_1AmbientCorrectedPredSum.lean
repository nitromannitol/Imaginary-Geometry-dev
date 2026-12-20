import IGBlueprint.Lib.N4_1AmbientMeanTiltOld
import IGBlueprint.Lib.N4_1AmbientIntegralCut

/-! Derive the actual corrected innovation limit at a common protected
stop from the two genuine point or tested mean reads. The old innovation
is the original Brownian minus its tilted correction. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsFiniteMeasure P] [IsFiniteMeasure Q] {X Y D : ℝ≥0 → Ω → ℝ}

theorem ambient_corrected_predSum_of_tilt (hQP : Q ≪ P) {p q b : Ω → ℝ → ℝ}
    (hp : ∀ ω, MemLp (p ω) 2 (volume.restrict (Ioi 0)))
    (hq : ∀ ω, MemLp (q ω) 2 (volume.restrict (Ioi 0)))
    {m₁ m₂ : ℝ} {M N J V : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (fun t ω => X t ω+D t ω) p) atTop (fun ω => m₁-M ω))
    (hNew : TendstoInMeasure Q (predSum Y b) atTop (fun ω => m₂-N ω))
    (hClock : TendstoInMeasure Q (predSum X q) atTop J)
    (hImage : TendstoInMeasure Q (predSum Y b) atTop J)
    (hDrift : TendstoInMeasure Q (predSum D p) atTop V)
    (hOldm : ∀ n, AEStronglyMeasurable (predSum (fun t ω => X t ω+D t ω) p n) P)
    (hDriftm : ∀ n, AEStronglyMeasurable (predSum D p n) Q)
    (hClockm : ∀ n, AEStronglyMeasurable (predSum X q n) Q)
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (hX : IsSqMart F Q X (clockA τ)) {K L : ℝ}
    (hpI : IsIntegrand F p K) (hqI : IsIntegrand F q L) :
    TendstoInMeasure Q (predSum X (fun ω u => p ω u-q ω u)) atTop
      (fun ω => N ω-M ω-(m₂-m₁)-V ω) := by
  obtain ⟨I,hI,hIL,hIp⟩ := hX.exists_limit_predSum hτ (ambient_isIntegrand_sub hpI hqI)
  have h := ambient_mean_difference_tilt_old hQP hp hq hOld hNew hClock hImage hDrift hIp hOldm hDriftm hClockm
  apply hIp.congr_right
  filter_upwards [h] with ω hω
  change N ω-M ω = m₂-m₁+I ω+V ω at hω
  linarith

end IGBlueprint.Lib.N4_1
