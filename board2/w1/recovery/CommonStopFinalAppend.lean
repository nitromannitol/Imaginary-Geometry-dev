
/-- The common conditional mean constructed from the coordinate process
satisfies both stopped identities at every measurable finite stop. -/
theorem diskGaussJoint_common_at (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {σ : Radial → ℝ≥0} (hσ : Measurable σ)
    (hT : IsStoppingTime (filt F P) (fun ω => (σ (X ω):WithTop ℝ≥0)))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval' : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n)
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField} (hM : Measurable M)
    (hConv : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B
      (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ))
      atTop (fun ω => J φ (X ω,σ (X ω))))
    (hEval : ∀ φ,∀ᵐ ω ∂P.restrict {ω | (σ (X ω):ℝ≥0∞)<(X ω).life},M (X ω,σ (X ω)) φ=-J φ (X ω,σ (X ω))) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    let ν := Q.restrict {p | (σ p.1:ℝ≥0∞)<p.1.life}
    let H := fun p : DiskPair => p.1.record a (σ p.1)
    let M' := fun p : DiskPair => M (p.1,σ p.1)+regular dWin (a.harmonic q C)
    GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (σ p.1)) ∧
      FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (σ p.1:ℝ≥0∞))
        (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (σ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  obtain ⟨N,hNm,hGreen,hMart⟩ := diskGaussJoint_green_at (C := C) hq ha hs hLaw hc hBc hσ hT hJ'm hJ' hG hEval'
  let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJ'm hLaw hG).1
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r∈IGBlueprint.Lib.RadTransfer.Cont := by
    rw [← hLaw]
    exact (ae_map_iff hs.2.1.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hc)
  have hLim (φ : DiskTest) := disk_common_joint_limit (C := C) hQfst hcont hσ hM φ
    (disk_common_mean_limit hq ha hs hLaw hc hσ hM hConv hEval φ)
  have he := disk_fieldMart_mean_unique hMart hLim
  exact ⟨disk_greenGiven_mean_congr hGreen he,⟨hLim,hMart.2⟩⟩
