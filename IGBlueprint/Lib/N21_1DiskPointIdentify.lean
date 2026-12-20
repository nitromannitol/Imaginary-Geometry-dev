import IGBlueprint.Lib.N21_1DiskPointLocal
import IGBlueprint.Lib.N21_1DiskPointBumpSum

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open InteractingSLE.GFF (bumpTest bumpMass)

/-- The two probability limits agree with the pointwise bump relation on
any path where the protecting clock reaches the test clock. -/
theorem ae_disk_bump_limit_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {N : ℕ} (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {T : ℝ≥0} {z : ℂ} {δ : ℝ} (hδ : 0<δ) (hBD : closedBall z δ⊆(dWin:Set ℂ))
    {J M : Ω → ℝ}
    (hJ : TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T:ℝ≥0∞) (X ω).life))
        (diskIntegrand N X (bumpTest z hδ hBD))) atTop J)
    (hM : TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (σ ω:ℝ≥0∞)))
        (diskPointIntegrand X σ z)) atTop M) :
    ∀ᵐ ω ∂P,radialValidityEvent N (X ω) → (T:ℝ≥0∞)<(X ω).life → σ ω=T →
      closedBall z δ⊆(X ω).dom T → J ω= -(δ^2*bumpMass)*M ω := by
  obtain ⟨ns,hns,hJs⟩ := hJ.exists_seq_tendsto_ae
  obtain ⟨ms,hms,hMs⟩ := (hM.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hJs,hMs] with ω hj hm hg ht hs hb
  have hj' := hj.comp hms.tendsto_atTop
  have hm' := tendsto_const_nhds.mul hm (a := -(δ^2*bumpMass))
  apply tendsto_nhds_unique hj'
  apply hm'.congr'
  exact Eventually.of_forall fun k => (disk_bump_predSum_eq hc hg (radialValidityEvent_valid (hc ω) hg) ht hs hδ hBD hb (ns (ms k))).symm

end IGBlueprint.Lib.N21_1Pair
