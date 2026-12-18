import IGBlueprint.Lib.N21_1DiskJoint
import IGBlueprint.Lib.N21_1DiskRecordRead
import IGBlueprint.Lib.N21_1DiskMeanVersion
import IGBlueprint.Lib.N21_1PairStoppedRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.RMk (Rec)
open InteractingSLE.Sec2.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The terminal constructed radial field has the exact conditional
character on every live stopped radial record. Its tested mean is the
initial profile minus the Borel reading of the stochastic integral. -/
theorem diskGauss_live_record_mean (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {T : Ω → ℝ≥0} (hT : IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    ∃ M : Rec → DiskField,Measurable M ∧
      (∀ φ : DiskTest,TendstoInMeasure (P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life})
        (predictableSum (fun ω t => against ((X ω).poisson t) φ) (fun t ω => (X ω).innovation a q b t)
          (fun ω => (T ω:ℝ≥0∞))) atTop (fun ω => -M ((X ω).record a (T ω)) φ)) ∧
      ∀ φ : DiskTest, ∀ A : Set Rec,MeasurableSet A →
        let E := {ω | (T ω:ℝ≥0∞)<(X ω).life ∧ (X ω).record a (T ω)∈A}
        ∫ p in E ×ˢ univ,cexp (I*((diskGaussField a.data.length X (fun ω => (X ω).life) J' p φ:ℝ):ℂ)) ∂(P.prod gam)=
          ∫ ω in E,charGaussian (M ((X ω).record a (T ω)) φ) (greenCov ((X ω).residual (T ω)) φ φ) ∂P := by
  letI : IsProbabilityMeasure P := hs.1
  have hXa : Adapted (filt F P) (fun t ω => (X ω).past t) :=
    fun t => (hs.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
  have hL : IsStoppingTime (filt F P) (fun ω => (X ω).life) := isStoppingTime_radial_life hXa
  let U (ω : Ω) := (min (T ω:ℝ≥0∞) (X ω).life).toNNReal
  have hUeq (ω : Ω) : (U ω:ℝ≥0∞)=min (T ω:ℝ≥0∞) (X ω).life :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
  have hUe : (fun ω => (U ω:WithTop ℝ≥0))=fun ω => min (T ω:WithTop ℝ≥0) (X ω).life := funext hUeq
  have hU : IsStoppingTime (filt F P) (fun ω => (U ω:WithTop ℝ≥0)) := hUe.symm ▸ hT.min hL
  have hUL (ω : Ω) : (U ω:ℝ≥0∞)≤(X ω).life := by rw [hUeq];exact min_le_right _ _
  obtain ⟨J,hJ,_,hEvalU⟩ := exists_diskGaussField hq ha hs hLaw hc hBc hU
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hread (φ : DiskTest) := exists_diskPredRecord_limit hq hc hs.2.2.2.2 hg (ae_of_all _ hUL) (hJ φ).2.2
  choose j hj using hread
  let M : Rec → DiskField := diskMeanFromTests j
  have hM : ∀ᵐ ω ∂P,diskMeanFromTests J ω=M ((X ω).record a (U ω)) := by
    filter_upwards [ae_all_iff.2 fun n : ℕ => (hj (diskGen n)).2] with ω hω
    unfold M diskMeanFromTests
    have he : (fun n => -J (diskGen n) ω)=fun n => -j (diskGen n) ((X ω).record a (U ω)) := funext fun n => congrArg Neg.neg (hω n).symm
    rw [he]
  have hMean (φ : DiskTest) : ∀ᵐ ω ∂P,M ((X ω).record a (U ω)) φ=-J φ ω := by
    filter_upwards [hM,ae_diskMeanFromTests hq ha hs hLaw hc hBc hU (fun φ => (hJ φ).1)
      (fun φ => (hJ φ).2.2) hEvalU φ] with ω h1 h2
    rw [← h1]
    exact h2
  refine ⟨M,measurable_diskMeanFromTests (fun φ => (hj φ).1),?_,fun φ A hA => ?_⟩
  · intro φ
    let S := {ω | (T ω:ℝ≥0∞)<(X ω).life}
    have hSm : MeasurableSet S := by
      have hh := measurable_live_atStop hT hXa
      exact (restartFiltration (filt F P) T hT).le 0 S hh
    have hJR : TendstoInMeasure (P.restrict S) (predSum (stoppedProcess B (fun ω => (U ω:ℝ≥0∞)))
        (diskIntegrand a.data.length X φ)) atTop (J φ) := by
      intro ε hε
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hJ φ).2.2 ε hε)
        (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
    refine hJR.congr (fun n => ?_) ?_
    · filter_upwards [ae_restrict_of_ae (s := S) hs.2.2.2.2,ae_restrict_of_ae (s := S) hg,ae_restrict_mem hSm] with ω hsol hgood hω
      have hUT : U ω=T ω := by
        apply ENNReal.coe_injective
        rw [hUeq,min_eq_left hω.le]
      have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol (fun ω => (U ω:ℝ≥0∞)) (hUL ω) φ n
      have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
      rw [he] at h
      rw [← h]
      unfold predictableSum
      simp [hUT]
    · filter_upwards [ae_restrict_of_ae (s := S) (hMean φ),ae_restrict_mem hSm] with ω hm hω
      have hUT : U ω=T ω := by
        apply ENNReal.coe_injective
        rw [hUeq,min_eq_left hω.le]
      rw [hUT] at hm
      rw [hm,neg_neg]
  let E := {ω | (T ω:ℝ≥0∞)<(X ω).life ∧ (X ω).record a (T ω)∈A}
  have hE0 : MeasurableSet[hT.measurableSpace] E := by
    have hm := measurable_live_atStop hT hXa
    have hr := measurable_record_atStop hT hXa hc a
    rw [restartFiltration_zero] at hm hr
    exact hm.inter (hr hA)
  have hEE : E ∩ {ω | (T ω:WithTop ℝ≥0)≤(X ω).life}=E := inter_eq_left.2 fun ω hω =>
    show (T ω:ℝ≥0∞)≤(X ω).life from hω.1.le
  have hEU : MeasurableSet[hU.measurableSpace] E := by
    have hh := (hT.measurableSet_inter_le_iff hL E).1 (hEE.symm ▸ hE0)
    rw [hEE] at hh
    exact (hT.min hL).measurableSpace_mono hU (fun ω => (congrFun hUe ω).ge) E hh
  have hchar := setIntegral_diskGauss_at hq ha hs hLaw hc hBc hU hL hUL
    (fun φ => (hJ φ).1) hJ'm (fun φ => (hJ φ).2.2) hJ' hEval hEU φ
  change (∫ p in E ×ˢ univ,cexp (I*((diskGaussField a.data.length X (fun ω => (X ω).life) J' p φ:ℝ):ℂ)) ∂(P.prod gam))=_
  rw [hchar]
  apply integral_congr_ae
  have hEm := (iSup_le fun t => (filt F P).le t) E ((hT.measurableSet E).1 hE0).1
  filter_upwards [ae_restrict_of_ae (s := E) (hMean φ),ae_restrict_of_ae (s := E) hg,ae_restrict_mem hEm] with ω hread hgood hω
  have hUT : U ω=T ω := by
    apply ENNReal.coe_injective
    rw [hUeq,min_eq_left hω.1.le]
  have hlt : (U ω:ℝ≥0∞)<(X ω).life := by rw [hUT];exact hω.1
  have hV := diskVCov_eq_greenCov (hc ω) hgood (fun ω => (U ω:ℝ≥0∞)) hlt φ φ
  change charGaussian (-J φ ω) (diskVCov a.data.length X (fun ω => (U ω:ℝ≥0∞)) φ φ ω)=_
  rw [hV,← hread,hUT,ENNReal.toNNReal_coe]

end IGBlueprint.Lib.N21_1Pair
