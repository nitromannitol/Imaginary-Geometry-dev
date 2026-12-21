
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

/-- A stopped tested limit respects pathwise vanishing of every grid
sum on the observation event, including nonmeasurable support conditions. -/
theorem disk_ae_dirTest_zero {q μ b : ℝ} {a : CircleWord} {M : Radial × ℝ≥0 → DiskField}
    {t : ℝ≥0} (φ : DiskTest)
    (hvalid : ∀ᵐ r ∂radial q μ a,r.valid)
    (hcont : ∀ᵐ r ∂radial q μ a,Continuous r.W)
    (hLim : TendstoInMeasure ((radial q μ a).restrict {r | (t:ℝ≥0∞)<r.life})
      (predictableSum (fun r t => against (r.poisson t) (dirTest φ)) (fun t r => r.innovation a q b t)
        (fun _ : Radial => (t:ℝ≥0∞))) atTop (fun r => -M (r,t) (dirTest φ))) :
    ∀ᵐ r ∂radial q μ a,(t:ℝ≥0∞)<r.life → tsupport φ⊆r.residual t → M (r,t) (dirTest φ)=0 := by
  let S : Set Radial := {r | (t:ℝ≥0∞)<r.life}
  have hS : MeasurableSet S := measurableSet_lt measurable_const IGBlueprint.Lib.OneUnique.measurable_life
  obtain ⟨v,hv,hAe⟩ := hLim.exists_seq_tendsto_ae
  apply (ae_restrict_iff' hS).1
  filter_upwards [hAe,ae_restrict_of_ae (s := S) hvalid,ae_restrict_of_ae (s := S) hcont,ae_restrict_mem hS] with r hr hv' hc ht hφ
  have hzero (n : ℕ) : predictableSum (fun r t => against (r.poisson t) (dirTest φ))
      (fun t r => r.innovation a q b t) (fun _ : Radial => (t:ℝ≥0∞)) (v n) r=0 :=
    radial_predictableSum_dirTest_zero hc hv' ht φ hφ q b a (v n)
  have hl := hr.congr (fun n => (hzero n))
  have h := tendsto_nhds_unique tendsto_const_nhds hl
  linarith

/-- From a simultaneous weakly continuous mean and its stopped limits,
the ambient absolute mean is harmonic on every live residual, on one
full-probability event. -/
theorem disk_ae_harmonic_of_common {q μ b C : ℝ} {a : CircleWord} {M : Radial × ℝ≥0 → DiskField}
    (hvalid : ∀ᵐ r ∂radial q μ a,r.valid)
    (hcont : ∀ᵐ r ∂radial q μ a,Continuous r.W)
    (hWeak : ∀ᵐ r ∂radial q μ a,∀ φ : DiskTest,ContinuousOn (fun t => M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life})
    (hLim : ∀ (φ : DiskTest) (t : ℝ≥0),TendstoInMeasure ((radial q μ a).restrict {r | (t:ℝ≥0∞)<r.life})
      (predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t)
        (fun _ : Radial => (t:ℝ≥0∞))) atTop (fun r => -M (r,t) φ)) :
    ∀ᵐ r ∂radial q μ a,∀ t : ℝ≥0,(t:ℝ≥0∞)<r.life →
      HarmonicDist (M (r,t)+regular dWin (a.harmonic q C)) (r.residual t) := by
  have hDy : ∀ᵐ r ∂radial q μ a,∀ (i : DiskBasisIndex) (j : ℕ×ℕ) (m k : ℕ),
      (dyad m k:ℝ≥0∞)<r.life → tsupport (diskLocalTest i j)⊆r.residual (dyad m k) →
      M (r,dyad m k) (dirTest (diskLocalTest i j))=0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun k =>
      disk_ae_dirTest_zero (diskLocalTest i j) hvalid hcont (hLim _ _)
  filter_upwards [hDy,hvalid,hWeak] with r hD hv hW t ht
  refine disk_harmonicDist_of_localTests (radial_residual_open hv ht).1 sdiff_subset fun i hi j => ?_
  rw [ContinuousLinearMap.add_apply,disk_regular_dirTest_zero,add_zero]
  have hzero (m : ℕ) : M (r,dyad m (flr m t)) (dirTest (diskLocalTest i j))=0 := by
    have hle := dyad_flr_le m t
    have hlive := (ENNReal.coe_le_coe.2 hle).trans_lt ht
    have hsub : r.residual t⊆r.residual (dyad m (flr m t)) := fun _ hz =>
      ⟨hz.1,fun h => hz.2 (image_mono (Icc_subset_Icc_right hle) h)⟩
    exact hD i j m (flr m t) hlive ((diskLocalTest_support i j).trans (hi.trans hsub))
  have hlim : Tendsto (fun m => dyad m (flr m t)) atTop (𝓝[{u : ℝ≥0 | (u:ℝ≥0∞)<r.life}] t) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr t,Eventually.of_forall fun m => (ENNReal.coe_le_coe.2 (dyad_flr_le m t)).trans_lt ht⟩
  have hh := ((hW (dirTest (diskLocalTest i j))) t ht).comp hlim
  have hzero' := hh.congr hzero
  exact (tendsto_nhds_unique tendsto_const_nhds hzero').symm
