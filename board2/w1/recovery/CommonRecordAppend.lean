
open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)

/-- A single Borel ambient distribution version gives the conditional
Gaussian and martingale identities at every completed record stop. -/
theorem exists_diskGaussJoint_common_recordStop (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    ∃ M : Radial × ℝ≥0 → DiskField,Measurable M ∧
      ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  obtain ⟨J,M,hJm,hMm,hAll,hStop⟩ := exists_diskSimultMean hq ha hsG hLaw hc hBc hJ'm hJ' hEval
  let M' (p : Radial × ℝ≥0) := M p+regular dWin (a.harmonic q C)
  refine ⟨M',(IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hMm,fun τ hτ => ?_⟩
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have hτσ : τ=ᵐ[radial q (b/Real.sqrt q) a] σ := hτ.1.ae_eq_mk
  have hT : IsStoppingTime G (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    isStoppingTime_radial_record hs.2.1 hs.2.2.2.1 (hLaw.symm ▸ hτ) hσ (hLaw.symm ▸ hτσ)
  have hTG : IsStoppingTime (filt G P) (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    fun t => Ito.le_usualAugmentation G P t _ (hT t)
  have hS := hStop (σ ∘ X) hTG
  obtain ⟨hGreen,hMart⟩ := diskGaussJoint_common_at (C := C) hq ha hsG hLaw hc hBc hσ hTG hJ'm hJ' hG hEval hMm
    (fun φ => (hS φ).1) (fun φ => (hS φ).2)
  let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
  let S : Set DiskPair := {p | (σ p.1:ℝ≥0∞)<p.1.life}
  let S' : Set DiskPair := {p | (τ p.1:ℝ≥0∞)<p.1.life}
  let ν := Q.restrict S
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJ'm hLaw hG).1
  have htQ : ∀ᵐ p ∂Q,τ p.1=σ p.1 := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ hτσ)
  have hSS : S=ᵐ[Q] S' := by
    filter_upwards [htQ] with p h
    change ((σ p.1:ℝ≥0∞)<p.1.life)=((τ p.1:ℝ≥0∞)<p.1.life)
    rw [h]
  have hν : Q.restrict S=Q.restrict S' := Measure.restrict_congr_set hSS
  have htν := ae_restrict_of_ae (s := S) htQ
  have hrec : (fun p : DiskPair => p.1.record a (τ p.1))=ᵐ[ν] fun p => p.1.record a (σ p.1) :=
    htν.mono fun p hp => by simp only [hp]
  have hMean : (fun p : DiskPair => M' (p.1,σ p.1))=ᵐ[ν] fun p => M' (p.1,τ p.1) :=
    htν.mono fun p hp => by simp only [hp]
  change GreenGiven (Q.restrict S') _ _ _ _ ∧ FieldMartAt (Q.restrict S') _ _ _ _ _ _
  rw [← hν]
  constructor
  · rw [disk_readSigma_congr hrec]
    have hM := disk_greenGiven_mean_congr hGreen hMean
    refine ⟨hM.1,hM.2.1,fun φ => (hM.2.2 φ).trans ?_⟩
    filter_upwards [htν] with p hp
    simp only [hp]
  · refine ⟨fun φ => (hMart.1 φ).congr (fun n => ?_) ?_,fun φ ψ => ?_⟩
    · filter_upwards [htν] with p hp
      unfold predictableSum
      simp only [hp]
    · filter_upwards [htν] with p hp
      simp only [hp]
    · filter_upwards [htν,hMart.2 φ ψ] with p hp hh
      rw [hp]
      exact hh
