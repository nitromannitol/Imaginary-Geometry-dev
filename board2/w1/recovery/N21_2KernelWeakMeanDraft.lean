import IGBlueprint.Lib.N21_2KernelLive
import IGBlueprint.Lib.N21_2DiskUnique
import IGBlueprint.Lib.N21_2WeakSealed
import IGBlueprint.Lib.N21_1DiskKernelsAll

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Ito
open InteractingSLE.Sec2.Assembly (PCode)

/-- Any reciprocal-word kernel has a common sealed mean that is weakly
continuous throughout the infinite live time interval. It obeys the
stopped conditional Gaussian and field martingale laws at every
completed radial record stop. -/
theorem disk_kernel_weak_mean (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {w v : ℝ} (hw : w-v∈Icc 0 (2*π)) :
    let a := CircleWord.reciprocal w v p.ρ
    let μ := p.b/Real.sqrt p.q
    let P := L a
    ∃ M : Radial×ℝ≥0→DiskField, Measurable M ∧
      (∀ᵐ r∂radial p.q μ a,r.sealedMeans a p.q p.b p.C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,Continuous (fun t=>M (r,t) φ)) ∧
      ∀ τ : Radial→ℝ≥0,RecordStop (radial p.q μ a) Radial.past τ →
        GreenGiven P (readSigma P (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd
          (fun x=>M (x.1,τ x.1)) (fun x=>x.1.residual (τ x.1)) ∧
        FieldMartAt P (fun t x=>x.1.innovation a p.q p.b t) (fun x=>(τ x.1:ℝ≥0∞))
          (fun x u=>x.1.poisson u) (a.harmonic p.q p.C) (fun x=>x.1.residual (τ x.1))
          (fun x=>M (x.1,τ x.1)) := by
  intro a μ P
  have ha : a.ordered := reciprocal_ordered hw
  have hk : ¬a.killed := IGBlueprint.Lib.N21_3.sw_not_killed (w:=w) (v:=v) (k:=1) p.ρ hp.2
  obtain ⟨P₀,hP₀,F,X,hs,hc,hLaw⟩ := exists_radialCode_experiment (μ:=μ) hp.1 ha hk
  letI : IsProbabilityMeasure P₀ := hP₀
  have hBc := continuous_codeNoise
  have hLife : IsStoppingTime (filt F P₀) (Radial.life ∘ X) :=
    fun t=>Ito.le_usualAugmentation F P₀ t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  obtain ⟨J,hJ,hG,hEval⟩ := exists_diskGaussField hp.1 ha hs hLaw hc hBc hLife
  have hJm (φ : DiskTest) := (hJ φ).1
  have hJlim (φ : DiskTest) := (hJ φ).2.2
  let Q := diskGaussJoint a p.q p.C P₀ X (Radial.life ∘ X) J
  obtain ⟨M,J₀,hMm,hJ₀m,hStop,hSealed,hStops⟩ :=
    exists_diskCommonSealed_continuous (C:=p.C) hp.1 ha hs hLaw hc hBc hJm hJlim hG hEval
  have hCouple := diskGaussJoint_coupling a p.q p.b p.C hs.2.1
    (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJm hLaw hG
  have hQf : Q.map Prod.fst=radial p.q μ a := hCouple.1
  have hP' := disk_kernel_live p hp hL hw
  haveI : IsProbabilityMeasure P := hP'.1
  have hPf : P.map Prod.fst=radial p.q μ a := by dsimp [μ]; rw [← N21_3.neg_seed_μ]; exact hP'.2.1
  haveI : IsProbabilityMeasure (radial p.q μ a) := by
    dsimp [μ,a]
    rw [← N21_3.neg_seed_μ]
    exact N21_3.isProbabilityMeasure_of_radialLaw (N21_3.radialLaw_reciprocal p hp hw)
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (μ:=Q) measurable_fst.aemeasurable).1 (hQf.symm ▸ inferInstanceAs (IsProbabilityMeasure (radial p.q μ a)))
  have hLive : ∀ᵐ r∂radial p.q μ a,r∈IGBlueprint.Lib.RadTransfer.Cont ∧ r.life=⊤ := by
    dsimp [μ]
    rw [← N21_3.neg_seed_μ]
    exact ae_reciprocal_cont_live p hp hw
  have hRestrict (τ : Radial→ℝ≥0) :
      Q.restrict {x : DiskPair | (τ x.1:ℝ≥0∞)<x.1.life}=Q := by
    apply Measure.restrict_eq_self_of_ae_mem
    have hh : ∀ᵐ r∂Q.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont ∧ r.life=⊤ := by rw [hQf];exact hLive
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hh] with x hx
    exact hx.2.symm ▸ ENNReal.coe_lt_top
  have hQStop (τ : Radial→ℝ≥0) (hτ : RecordStop (radial p.q μ a) Radial.past τ) :
      GreenGiven Q (readSigma Q (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd
        (fun x=>M (x.1,τ x.1)) (fun x=>x.1.residual (τ x.1)) ∧
      FieldMartAt Q (fun t x=>x.1.innovation a p.q p.b t) (fun x=>(τ x.1:ℝ≥0∞))
        (fun x u=>x.1.poisson u) (a.harmonic p.q p.C) (fun x=>x.1.residual (τ x.1))
        (fun x=>M (x.1,τ x.1)) := by
    have h := hStops τ hτ
    change GreenGiven (Q.restrict _) _ _ _ _ ∧ FieldMartAt (Q.restrict _) _ _ _ _ _ _ at h
    rw [hRestrict τ] at h
    exact h
  obtain ⟨_,_,hPc,M',hM'⟩ := hP'
  have he : Q=P := by
    apply disk_joint_unique_live (a:=a) (q:=p.q) (b:=p.b) (C:=p.C) (hQf.trans hPf.symm) (hQf.symm ▸ hLive)
      (measurable_radial_record_reciprocal w v p.ρ) (M₁:=fun r t=>M (r,t)) (M₂:=M') _ hM'
    intro t
    exact hQStop (fun _=>t) (radialRecordStop_const _ t)
  refine ⟨M,hMm,?_ ,?_⟩
  · filter_upwards [hSealed,hLive] with r hr hrl
    refine ⟨hr.1,fun φ=>?_⟩
    simpa [hrl.2,ENNReal.coe_lt_top,continuousOn_univ] using hr.2 φ
  · intro τ hτ
    exact he ▸ hQStop τ hτ

end IGBlueprint.Lib.N21_2
