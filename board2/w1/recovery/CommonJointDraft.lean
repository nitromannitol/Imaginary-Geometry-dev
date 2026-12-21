import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskJointStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- Transfer a tested stochastic mean limit from the radial law to any
joint law with that first marginal, including the live restriction. -/
theorem disk_common_joint_limit {Q : Measure DiskPair}
    (hQfst : Q.map Prod.fst=radial q (b/Real.sqrt q) a)
    (hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r∈IGBlueprint.Lib.RadTransfer.Cont)
    {σ : Radial → ℝ≥0} (hσ : Measurable σ) {M : Radial × ℝ≥0 → DiskField} (hM : Measurable M)
    (φ : DiskTest)
    (hConv : TendstoInMeasure ((radial q (b/Real.sqrt q) a).restrict {r | (σ r:ℝ≥0∞)<r.life})
       (predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t)
          (fun r => (σ r:ℝ≥0∞))) atTop (fun r => -M (r,σ r) φ)) :
    TendstoInMeasure (Q.restrict {p | (σ p.1:ℝ≥0∞)<p.1.life})
      (predictableSum (fun p t => against (p.1.poisson t) φ) (fun t p => p.1.innovation a q b t)
        (fun p => (σ p.1:ℝ≥0∞))) atTop
      (fun p => against (a.harmonic q C) φ-(M (p.1,σ p.1)+regular dWin (a.harmonic q C)) φ) := by
  let S : Set Radial := {r | (σ r:ℝ≥0∞)<r.life}
  let ν := (radial q (b/Real.sqrt q) a).restrict S
  let νQ := Q.restrict (Prod.fst ⁻¹' S)
  have hS : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hσ) IGBlueprint.Lib.OneUnique.measurable_life
  have hνmap : νQ.map Prod.fst=ν := by
    change (Q.restrict (Prod.fst ⁻¹' S)).map Prod.fst=(radial q (b/Real.sqrt q) a).restrict S
    rw [← hQfst,Measure.restrict_map measurable_fst hS]
  let f (n : ℕ) (r : Radial) := diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial r)
  let g (r : Radial) := -M (r,σ r) φ
  have hfm (n : ℕ) : Measurable (f n) := (measurable_diskPredRead a q b (measurable_coe_nnreal_ennreal.comp hσ) φ n).comp measurable_encodeRadial
  have hgm : Measurable g := ((measurable_distOn_apply φ).comp (hM.comp (measurable_id.prodMk hσ))).neg
  have hC : ∀ᵐ r ∂ν,r∈IGBlueprint.Lib.RadTransfer.Cont := ae_restrict_of_ae hcont
  have hFR : TendstoInMeasure ν f atTop g := hConv.congr (fun n => ae_disk_raw_sum_eq_read hC σ φ n) (EventuallyEq.refl _ _)
  have hFQ := (disk_tendstoInMeasure_map_iff (P := νQ) (X := Prod.fst) measurable_fst hfm hgm).1 (hνmap.symm ▸ hFR)
  have hQC := ae_of_ae_map measurable_fst.aemeasurable (hνmap.symm ▸ hC)
  refine hFQ.congr (fun n => ?_) ?_
  · filter_upwards [hQC] with p hp
    exact diskPredRead_encode a q b (fun r => (σ r:ℝ≥0∞)) φ n hp
  · exact ae_of_all _ fun p => by
      change -M (p.1,σ p.1) φ = against (a.harmonic q C) φ-(M (p.1,σ p.1)+regular dWin (a.harmonic q C)) φ
      rw [ContinuousLinearMap.add_apply,IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
      unfold against
      ring

end IGBlueprint.Lib.N21_1Pair
