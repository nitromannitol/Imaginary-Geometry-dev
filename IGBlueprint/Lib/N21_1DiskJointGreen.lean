import IGBlueprint.Lib.N21_1DiskGreenGivenRead
import IGBlueprint.Lib.N21_1DiskLiveChar
import IGBlueprint.Lib.N21_1DiskMeasureLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.RMk (Rec)
open LQGMetric

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The constructed terminal joint law satisfies the frozen full
conditional Gaussian field relation at every live finite radial stop,
with a distribution-valued mean for that stop. -/
theorem diskGaussJoint_green_at (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {σ : Radial → ℝ≥0} (hσm : Measurable σ)
    (hT : IsStoppingTime (filt F P) (fun ω => (σ (X ω):WithTop ℝ≥0)))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    let ν := Q.restrict {p | (σ p.1:ℝ≥0∞)<p.1.life}
    let H := fun p : DiskPair => p.1.record a (σ p.1)
    ∃ M : Radial → DiskField,Measurable M ∧ GreenGiven ν (readSigma ν H) Prod.snd (M ∘ Prod.fst)
      (fun p : DiskPair => p.1.residual (σ p.1)) ∧
      FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (σ p.1:ℝ≥0∞))
        (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (σ p.1)) (M ∘ Prod.fst) := by
  letI : IsProbabilityMeasure P := hs.1
  let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
  let S : Set DiskPair := {p | (σ p.1:ℝ≥0∞)<p.1.life}
  let ν := Q.restrict S
  let H (p : DiskPair) := p.1.record a (σ p.1)
  let H₀ (r : Radial) := (decodeRadial (encodeRadial r)).record a (σ r)
  let A (p : DiskPair) := p.1.residual (σ p.1)
  let R := regular dWin (a.harmonic q C)
  let h₀ := diskGaussField a.data.length X (fun ω => (X ω).life) J'
  let Z (p : Ω × (ℕ → ℝ)) := (X p.1,h₀ p+R)
  let T := σ ∘ X
  let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  have hLife := IGBlueprint.Lib.OneUnique.measurable_life
  have hS : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hσm.comp measurable_fst)) (hLife.comp measurable_fst)
  have hZ : Measurable Z := measurable_diskGaussPair a q C hs.2.1 (hLife.comp hs.2.1) hJ'm
  have hH₀m : Measurable H₀ := (measurable_record_eval a).comp (measurable_encodeRadial.prodMk hσm)
  have hQ : Q=(P.prod gam).map Z := rfl
  have hν : ν=((P.prod gam).restrict (E ×ˢ univ)).map Z := by
    change Q.restrict S=_
    rw [hQ,Measure.restrict_map hZ hS]
    have he : Z ⁻¹' S=E ×ˢ (univ : Set (ℕ → ℝ)) := by ext p; simp [Z,S,E,T]
    rw [he]
  letI : IsFiniteMeasure Q := by rw [hQ]; infer_instance
  letI : IsFiniteMeasure ν := by change IsFiniteMeasure (Q.restrict S);infer_instance
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (hLife.comp hs.2.1) hJ'm hLaw hG).1
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r∈IGBlueprint.Lib.RadTransfer.Cont := by
    rw [← hLaw]
    exact (ae_map_iff hs.2.1.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hc)
  have hC := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ hcont)
  have hg := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ ae_radialValidityEvent (μ := b/Real.sqrt q) hq ha)
  have hH : H=ᵐ[ν] H₀ ∘ Prod.fst := by
    filter_upwards [ae_restrict_of_ae (s := S) hC] with p hp
    change p.1.record a (σ p.1)=(decodeRadial (encodeRadial p.1)).record a (σ p.1)
    rw [decodeRadial_encode hp]
  obtain ⟨M,hM,hConv,hChar⟩ := diskGauss_live_record_mean hq ha hs hLaw hc hBc hT hJ'm hJ' hEval
  let M₁ (r : Rec) := M r+R
  have hM₁ : Measurable M₁ := (IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hM
  have hCov (φ : DiskTest) : (fun p => greenCov (A p) φ φ)=ᵐ[ν] fun p => diskRecordCov φ φ (H₀ p.1) := by
    filter_upwards [ae_restrict_of_ae (s := S) hC,ae_restrict_of_ae (s := S) hg,ae_restrict_mem hS,hH] with p pc pg ps ph
    rw [← show H p=H₀ p.1 from ph]
    exact (diskRecordCov_eq a pc pg (σ p.1) ps φ φ).symm
  have hPos (φ : DiskTest) : ∀ᵐ p ∂ν,0≤greenCov (A p) φ φ := by
    filter_upwards [ae_restrict_of_ae (s := S) hC,ae_restrict_of_ae (s := S) hg,ae_restrict_mem hS] with p pc pg ps
    exact disk_greenCov_self_nonneg (radial_residual_open (radialValidityEvent_valid pc pg) ps).1 sdiff_subset φ
  have hMart : FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (σ p.1:ℝ≥0∞))
      (fun p => p.1.poisson) (a.harmonic q C) A (M₁ ∘ H₀ ∘ Prod.fst) := by
    constructor
    · intro φ
      let S₀ : Set Radial := {r | (σ r:ℝ≥0∞)<r.life}
      let ν₀ := (radial q (b/Real.sqrt q) a).restrict S₀
      have hS₀ : MeasurableSet S₀ := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hσm) hLife
      have hMapR : (P.restrict E).map X=ν₀ := by
        change (P.restrict (X ⁻¹' S₀)).map X=(radial q (b/Real.sqrt q) a).restrict S₀
        rw [← hLaw,Measure.restrict_map hs.2.1 hS₀]
      have hνmap : ν.map Prod.fst=ν₀ := by
        change (Q.restrict (Prod.fst ⁻¹' S₀)).map Prod.fst=(radial q (b/Real.sqrt q) a).restrict S₀
        rw [← hQfst,Measure.restrict_map measurable_fst hS₀]
        rfl
      let f (n : ℕ) (r : Radial) := diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial r)
      let g (r : Radial) := -M (H₀ r) φ
      have hfm (n : ℕ) : Measurable (f n) := (measurable_diskPredRead a q b (measurable_coe_nnreal_ennreal.comp hσm) φ n).comp measurable_encodeRadial
      have hgm : Measurable g := ((measurable_distOn_apply φ).comp (hM.comp hH₀m)).neg
      have hFC : TendstoInMeasure (P.restrict E) (fun n => f n ∘ X) atTop (g ∘ X) := by
        refine (hConv φ).congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
        · exact (diskPredRead_encode a q b (fun r => (σ r:ℝ≥0∞)) φ n (hc ω)).symm
        · change -M ((X ω).record a (T ω)) φ=-M (H₀ (X ω)) φ
          unfold H₀ T
          rw [decodeRadial_encode (hc ω)]
          rfl
      have hFR := (disk_tendstoInMeasure_map_iff hs.2.1 hfm hgm).2 hFC
      rw [hMapR] at hFR
      have hFQ := (disk_tendstoInMeasure_map_iff (P := ν) (X := Prod.fst) measurable_fst hfm hgm).1 (hνmap.symm ▸ hFR)
      refine hFQ.congr (fun n => ?_) ?_
      · filter_upwards [ae_restrict_of_ae (s := S) hC] with p hp
        exact diskPredRead_encode a q b (fun r => (σ r:ℝ≥0∞)) φ n hp
      · exact ae_of_all _ fun p => by
          change -M (H₀ p.1) φ=against (a.harmonic q C) φ-(M (H₀ p.1)+R) φ
          rw [ContinuousLinearMap.add_apply,IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
          unfold against
          ring
    · intro φ ψ
      filter_upwards [ae_restrict_of_ae (s := S) hC,ae_restrict_of_ae (s := S) hg,ae_restrict_mem hS] with p pc pg ps
      rw [ENNReal.coe_toReal,points_diskWin]
      exact (radial_tested_green_of_certificate pc pg (σ p.1) ps φ ψ).2
  refine ⟨M₁ ∘ H₀,hM₁.comp hH₀m,?_,hMart⟩
  apply diskGreenGiven_of_record_reads measurable_snd (hH₀m.comp measurable_fst) hH hM₁ hCov hPos
  intro φ K hK
  have hK₀ : MeasurableSet ((H₀ ∘ (Prod.fst : DiskPair → Radial)) ⁻¹' K) := (hH₀m.comp measurable_fst) hK
  have hf : Measurable fun p : DiskPair => cis (p.2 φ) :=
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      ((measurable_distOn_apply φ).comp measurable_snd)).mul_const _))
  let g (p : DiskPair) := charGaussian (M₁ (H₀ p.1) φ) (greenCov (A p) φ φ)
  have hgm : AEStronglyMeasurable g ν := by
    have hGm : Measurable fun p : DiskPair => charGaussian (M₁ (H₀ p.1) φ) (diskRecordCov φ φ (H₀ p.1)) :=
      (show Continuous fun u : ℝ × ℝ => charGaussian u.1 u.2 by unfold charGaussian;fun_prop).measurable.comp
        ((((measurable_distOn_apply φ).comp hM₁).prodMk (measurable_diskRecordCov φ φ)).comp (hH₀m.comp measurable_fst))
    exact ⟨_,hGm.stronglyMeasurable,(hCov φ).mono fun p hp => congrArg (charGaussian (M₁ (H₀ p.1) φ)) hp⟩
  change (∫ p in (H₀ ∘ Prod.fst) ⁻¹' K,cis (p.2 φ) ∂ν)=∫ p in (H₀ ∘ Prod.fst) ⁻¹' K,g p ∂ν
  rw [hν] at hgm ⊢
  rw [setIntegral_map hK₀ hf.aestronglyMeasurable hZ.aemeasurable,setIntegral_map hK₀ hgm hZ.aemeasurable]
  rw [Measure.restrict_restrict (hZ hK₀)]
  let E₁ := {ω | (T ω:ℝ≥0∞)<(X ω).life ∧ (X ω).record a (T ω)∈K}
  have hpre : Z ⁻¹' ((H₀ ∘ Prod.fst) ⁻¹' K) ∩ (E ×ˢ univ)=E₁ ×ˢ univ := by
    ext p
    change (decodeRadial (encodeRadial (X p.1))).record a (T p.1)∈K ∧ (p.1∈E ∧ p.2∈univ) ↔ p.1∈E₁ ∧ p.2∈univ
    rw [decodeRadial_encode (hc p.1)]
    simp [E,E₁,and_comm]
  rw [hpre]
  have hh (p : Ω × (ℕ → ℝ)) : cis ((Z p).2 φ)=cis (R φ)*cexp (I*(h₀ p φ:ℂ)) := by
    change cis ((h₀ p+R) φ)=_
    rw [ContinuousLinearMap.add_apply,IGBlueprint.Lib.N21_1.cis_add]
    unfold cis
    rw [mul_comm (cexp ((h₀ p φ:ℂ)*I)),mul_comm (h₀ p φ:ℂ) I]
  have hh' (p : Ω × (ℕ → ℝ)) : g (Z p)=cis (R φ)*charGaussian (M ((X p.1).record a (T p.1)) φ)
      (greenCov ((X p.1).residual (T p.1)) φ φ) := by
    unfold g M₁ H₀ A Z T
    rw [decodeRadial_encode (hc p.1),ContinuousLinearMap.add_apply,charGaussian,charGaussian,cis,← Complex.exp_add]
    congr 1
    simp only [Function.comp_apply]
    push_cast
    ring
  simp_rw [hh,hh',integral_const_mul]
  congr 1
  have hR : (∫ p in E₁ ×ˢ univ,charGaussian (M ((X p.1).record a (T p.1)) φ)
      (greenCov ((X p.1).residual (T p.1)) φ φ) ∂(P.prod gam))=
      ∫ ω in E₁,charGaussian (M ((X ω).record a (T ω)) φ) (greenCov ((X ω).residual (T ω)) φ φ) ∂P := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    let f (ω : Ω) := charGaussian (M ((X ω).record a (T ω)) φ) (greenCov ((X ω).residual (T ω)) φ φ)
    change (∫ p : Ω × (ℕ → ℝ),f p.1 ∂(P.restrict E₁).prod gam)=∫ ω in E₁,f ω ∂P
    rw [integral_fun_fst,probReal_univ,one_smul]
  rw [hR]
  exact hChar φ K hK

end IGBlueprint.Lib.N21_1Pair
