import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskJointStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A field martingale limit determines the entire ambient distribution
almost surely, by the countable coordinate family. -/
theorem disk_fieldMart_mean_unique {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    {p : Ω → ℝ≥0 → ℂ → ℝ} {m : ℂ → ℝ} {A : Ω → Set ℂ}
    {M N : Ω → DiskField} (hM : FieldMartAt P B τ p m A M)
    (hN : ∀ φ : DiskTest,TendstoInMeasure P
      (predictableSum (fun ω t => against (p ω t) φ) B τ) atTop (fun ω => against m φ-N ω φ)) :
    M =ᵐ[P] N := by
  have h (c : CoordJ) := tendstoInMeasure_ae_unique (hM.1 (comb dWin c)) (hN (comb dWin c))
  filter_upwards [ae_all_iff.2 h] with ω hw
  apply injective_pairJ dWin
  funext c
  change M ω (comb dWin c)=N ω (comb dWin c)
  have hc := hw c
  change against m (comb dWin c)-M ω (comb dWin c)=against m (comb dWin c)-N ω (comb dWin c) at hc
  linarith

/-- Conditional Gaussian character and the stopped martingale identity
survive equality almost everywhere of the chosen distribution version. -/
theorem disk_greenGiven_mean_congr {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {G : MeasurableSpace Ω} {h M N : Ω → DiskField} {A : Ω → Set ℂ}
    (hM : GreenGiven (mΩ := mΩ) P G h M A) (he : M =ᵐ[P] N) : GreenGiven (mΩ := mΩ) P G h N A := by
  refine ⟨hM.1.congr he,fun S hS => ?_,fun φ => (hM.2.2 φ).trans (he.mono fun ω hω => by
    change charGaussian (M ω φ) _ = charGaussian (N ω φ) _
    rw [hω])⟩
  obtain ⟨E,hE,hEq⟩ := hM.2.1 S hS
  exact ⟨E,hE,(he.and hEq).mono fun ω hw => by
    change N ω ∈ S ↔ ω ∈ E
    rw [← hw.1]
    exact hw.2⟩

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The single simultaneous mean has the required stopped tested
martingale limit on a measurable live restriction of the radial law. -/
theorem disk_common_mean_limit (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {σ : Radial → ℝ≥0} (hσ : Measurable σ)
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField}
    (hM : Measurable M)
    (hConv : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B
      (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ))
      atTop (fun ω => J φ (X ω,σ (X ω))))
    (hEval : ∀ φ,∀ᵐ ω ∂P.restrict {ω | (σ (X ω):ℝ≥0∞)<(X ω).life},
      M (X ω,σ (X ω)) φ=-J φ (X ω,σ (X ω))) (φ : DiskTest) :
    let ν := (radial q (b/Real.sqrt q) a).restrict {r | (σ r:ℝ≥0∞)<r.life}
    TendstoInMeasure ν (predictableSum (fun r t => against (r.poisson t) φ)
      (fun t r => r.innovation a q b t) (fun r => (σ r:ℝ≥0∞))) atTop
      (fun r => -M (r,σ r) φ) := by
  let S : Set Radial := {r | (σ r:ℝ≥0∞)<r.life}
  let E : Set Ω := X ⁻¹' S
  let ν := (radial q (b/Real.sqrt q) a).restrict S
  have hS : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hσ)
    IGBlueprint.Lib.OneUnique.measurable_life
  have hE := hs.2.1 hS
  have hMap : (P.restrict E).map X=ν := by
    change (P.restrict (X ⁻¹' S)).map X = (radial q (b/Real.sqrt q) a).restrict S
    rw [← hLaw,Measure.restrict_map hs.2.1 hS]
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hJR : TendstoInMeasure (P.restrict E) (predSum (stoppedProcess B
      (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ))
        atTop (fun ω => J φ (X ω,σ (X ω))) := by
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hConv φ) ε hε)
      (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
  let f (n : ℕ) (r : Radial) := diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial r)
  let g (r : Radial) := -M (r,σ r) φ
  have hfm (n : ℕ) : Measurable (f n) := (measurable_diskPredRead a q b
    (measurable_coe_nnreal_ennreal.comp hσ) φ n).comp measurable_encodeRadial
  have hgm : Measurable g := ((measurable_distOn_apply φ).comp (hM.comp (measurable_id.prodMk hσ))).neg
  have hFC : TendstoInMeasure (P.restrict E) (fun n => f n ∘ X) atTop (g ∘ X) := by
    refine hJR.congr (fun n => ?_) ?_
    · filter_upwards [ae_restrict_of_ae (s := E) hs.2.2.2.2,ae_restrict_of_ae (s := E) hg,ae_restrict_mem hE] with ω hsol hgood hω
      have hlt : (σ (X ω):ℝ≥0∞)<(X ω).life := hω
      have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
        (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life) (min_le_right _ _) φ n
      have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
      rw [he] at h
      refine h.symm.trans ?_
      change _=diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial (X ω))
      rw [diskPredRead_encode a q b (fun r => (σ r:ℝ≥0∞)) φ n (hc ω)]
      unfold predictableSum
      simp only [min_eq_left hlt.le]
    · filter_upwards [hEval φ] with ω hw
      change J φ (X ω,σ (X ω))=-M (X ω,σ (X ω)) φ
      rw [hw,neg_neg]
  have hFR := (disk_tendstoInMeasure_map_iff hs.2.1 hfm hgm).2 hFC
  rw [hMap] at hFR
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r∈IGBlueprint.Lib.RadTransfer.Cont := by
    rw [← hLaw]
    exact (ae_map_iff hs.2.1.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hc)
  refine hFR.congr (fun n => ?_) (EventuallyEq.refl (ae ν) _)
  exact (ae_disk_raw_sum_eq_read (ae_restrict_of_ae (s := S) hcont) σ φ n).symm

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


open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)

/-- A common stopped mean version gives the completed-record identities. -/
theorem diskGaussJoint_recordStop_of_common (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n)
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField} (hMm : Measurable M)
    (hStop : ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt (hullFilt F P) P) (fun ω => (T ω:WithTop ℝ≥0)) →
      ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω))) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)+regular dWin (a.harmonic q C)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  let M' (p : Radial × ℝ≥0) := M p+regular dWin (a.harmonic q C)
  intro Q₀ τ hτ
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
    rfl
  · refine ⟨fun φ => (hMart.1 φ).congr (fun n => ?_) ?_,fun φ ψ => ?_⟩
    · filter_upwards [htν] with p hp
      unfold predictableSum
      simp only [hp]
    · filter_upwards [htν] with p hp
      simp only [hp]
    · filter_upwards [htν,hMart.2 φ ψ] with p hp hh
      rw [hp]
      exact hh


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
  exact ⟨M',(IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hMm,
    diskGaussJoint_recordStop_of_common hq ha hs hLaw hc hBc hJ'm hJ' hG hEval hMm hStop⟩

end IGBlueprint.Lib.N21_1Pair

