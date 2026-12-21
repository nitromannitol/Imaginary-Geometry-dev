import IGBlueprint.Lib.N21_1DiskParamLimit

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito

open IGBlueprint.Lib.N2_2Noise (gam)
open LQGMetric

/-- The Gaussian mixture depends on the radial path and terminal reads;
changing the sample space along a measurable radial observation preserves
its joint law. -/
theorem diskGaussJoint_map_radial {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Radial} (hX : Measurable X)
    (a : CircleWord) (q C : ℝ) {I : DiskTest → Ω → ℝ} {J : DiskTest → Radial → ℝ}
    (hJ : ∀ φ,Measurable (J φ)) (hEq : ∀ φ,(J φ ∘ X)=ᵐ[P] I φ) :
    diskGaussJoint a q C (P.map X) id Radial.life J=
      diskGaussJoint a q C P X (Radial.life ∘ X) I := by
  unfold diskGaussJoint
  have hprod : (P.map X).prod gam=(P.prod gam).map (Prod.map X id) := by
    rw [← Measure.map_prod_map P gam hX measurable_id,Measure.map_id]
  rw [hprod]
  have hτ := IGBlueprint.Lib.OneUnique.measurable_life
  rw [Measure.map_map (measurable_diskGaussPair a q C measurable_id hτ hJ) (hX.prodMap measurable_id)]
  apply Measure.map_congr
  have hA : ∀ᵐ ω ∂P,∀ n,J (diskGen n) (X ω)=I (diskGen n) ω := ae_all_iff.2 fun n => hEq (diskGen n)
  have hfst : (P.prod gam).map Prod.fst=P := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hp := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hA)
  filter_upwards [hp] with p he
  have hval : diskGaussValues a.data.length id Radial.life J (X p.1,p.2)=
      diskGaussValues a.data.length X (Radial.life ∘ X) I p := by
    funext n
    unfold diskGaussValues
    change -J (diskGen n) (X p.1)+_ = -I (diskGen n) p.1+_
    rw [he n]
    rfl
  change (X p.1,pairJInv dWin (diskGenLift (diskGaussValues a.data.length id Radial.life J (X p.1,p.2)))+_) =
    (X p.1,pairJInv dWin (diskGenLift (diskGaussValues a.data.length X (Radial.life ∘ X) I p))+_)
  rw [hval]

/-- The deterministic harmonic distribution is jointly Borel in the word. -/
theorem measurable_diskInitialMean (q C : ℝ) :
    Measurable (fun a : CircleWord => regular dWin (a.harmonic q C)) := by
  apply measurable_distOn_iff.2
  intro φ
  have he : (fun a : CircleWord => regular dWin (a.harmonic q C) φ)=fun a : CircleWord => ∫ z,a.harmonic q C z*φ z :=
    funext fun a => IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C) φ
  rw [he]
  exact ((measurable_wordHarmonic q C).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- Borel mixture law on each fixed-length word space. -/
theorem measurable_paramDiskJoint (q b C : ℝ) (hq : 0<q) (N : ℕ)
    {J : DiskTest → ParamWord N × Radial → ℝ} (hJ : ∀ φ,Measurable (J φ)) :
    Measurable (fun u => diskGaussJoint (paramWord N u) q C (paramRadialKernel q (b/Real.sqrt q) hq N u)
      id Radial.life (fun φ r => J φ (u,r))) := by
  let κ := paramRadialKernel q (b/Real.sqrt q) hq N
  let K : Kernel (ParamWord N) (Radial × (ℕ → ℝ)) :=
    ⟨fun u => (κ u).prod gam,(InteractingSLE.Exist.Param12.measurable_prod_const gam).comp κ.measurable⟩
  haveI : IsFiniteKernel K := by
    refine ⟨1,by simp,fun u => ?_⟩
    change ((κ u).prod gam) univ≤1
    rw [← Set.univ_prod_univ,Measure.prod_prod,show gam univ=1 from measure_univ,mul_one]
    change (if (paramWord N u).ordered then radial q (b/Real.sqrt q) (paramWord N u) else 0) univ≤1
    by_cases hu : (paramWord N u).ordered
    · rw [if_pos hu]
      letI := (radial_probKernelOn q (b/Real.sqrt q) hq).2 _ hu
      simp
    · simp [hu]
  let L (p : ParamWord N × (Radial × (ℕ → ℝ))) : DiskPair :=
    (p.2.1,diskGaussField N Prod.snd (Radial.life ∘ Prod.snd) J ((p.1,p.2.1),p.2.2)+
      regular dWin ((paramWord N p.1).harmonic q C))
  have hL : Measurable L := by
    apply measurable_snd.fst.prodMk
    apply measurable_distOn_iff.2
    intro φ
    exact ((measurable_distOn_apply φ).comp ((measurable_diskGaussField measurable_snd
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd) N hJ).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))).add
      ((measurable_distOn_apply φ).comp ((measurable_diskInitialMean q C).comp ((measurable_paramWord N).comp measurable_fst)))
  apply Measure.measurable_of_measurable_coe _
  intro E hE
  have he : (fun u => diskGaussJoint (paramWord N u) q C (κ u) id Radial.life
      (fun φ r => J φ (u,r)) E)=fun u => K u (Prod.mk u ⁻¹' (L ⁻¹' E)) := by
    funext u
    unfold diskGaussJoint
    have hlen : (paramWord N u).data.length=N := by simp [paramWord]
    have hsection (φ : DiskTest) : Measurable (fun r => J φ (u,r)) := (hJ φ).comp (measurable_const.prodMk measurable_id)
    have hm := measurable_diskGaussPair (paramWord N u) q C (X := id) measurable_id
      (τ := Radial.life) IGBlueprint.Lib.OneUnique.measurable_life hsection
    rw [Measure.map_apply hm hE,hlen]
    rfl
  rw [he]
  exact Kernel.measurable_kernel_prodMk_left (κ := K) (hL hE)

/-- The joint field law admits a measurable choice on all ordered words,
and agrees with every Gaussian mixture construction from the terminal
integrals in a continuous radial experiment. -/
theorem exists_diskJointKernel (q b C : ℝ) (hq : 0<q) :
    ∃ L : CircleWord → Measure DiskPair,Measurable L ∧
      (∀ a, a.ordered → Coupling (L a) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
        GFF (L a) (fun p => a.absolute q b p.2) (a.harmonic q C+insertion (a.strength q) b)) ∧
      ∀ (a : CircleWord),a.ordered → ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
        (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ),
        RadialSDE q (b/Real.sqrt q) a P F X B → P.map X=radial q (b/Real.sqrt q) a →
        (∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) →
        ∀ I : DiskTest → Ω → ℝ,
          (∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
            (diskIntegrand a.data.length X φ)) atTop (I φ)) →
          L a=diskGaussJoint a q C P X (Radial.life ∘ X) I := by
  choose J hJ hI using exists_paramDiskTerminalRead q b hq
  let L (a : CircleWord) := diskGaussJoint a q C
    (paramRadialKernel q (b/Real.sqrt q) hq a.data.length (readParamWord a.data.length a))
    id Radial.life (fun φ r => J a.data.length φ (readParamWord a.data.length a,r))
  have hL : Measurable L := by
    apply measurable_word_of_fixedLength
    intro N
    have he : L ∘ paramWord N=fun u => diskGaussJoint (paramWord N u) q C
        (paramRadialKernel q (b/Real.sqrt q) hq N u) id Radial.life (fun φ r => J N φ (u,r)) := by
      funext u
      have hread (M : ℕ) (v : ParamWord M) : readParamWord M (paramWord M v)=v := by
        apply Prod.ext
        · rfl
        · funext i
          simp [readParamWord,paramWord,List.getElem?_ofFn,i.isLt]
      let f (M : ℕ) := diskGaussJoint (paramWord N u) q C
        (paramRadialKernel q (b/Real.sqrt q) hq M (readParamWord M (paramWord N u)))
        id Radial.life (fun φ r => J M φ (readParamWord M (paramWord N u),r))
      change f (paramWord N u).data.length = _
      rw [paramWord_length]
      simp only [f,hread]
    rw [he]
    exact measurable_paramDiskJoint q b C hq N (hJ N)
  have hAgree (a : CircleWord) (ha : a.ordered) (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ)
      (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
      (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
      (I : DiskTest → Ω → ℝ) (hLim : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
        (diskIntegrand a.data.length X φ)) atTop (I φ)) : L a=diskGaussJoint a q C P X (Radial.life ∘ X) I := by
    letI : IsProbabilityMeasure P := hs.1
    let N := a.data.length
    let u := readParamWord N a
    have he : paramWord N u=a := paramWord_read N rfl
    have hu : (paramWord N u).ordered := he.symm ▸ ha
    have hk : paramRadialKernel q (b/Real.sqrt q) hq N u=P.map X := by
      change (if (paramWord N u).ordered then radial q (b/Real.sqrt q) (paramWord N u) else 0)=_
      rw [if_pos hu,he,hLaw]
    change diskGaussJoint a q C (paramRadialKernel q (b/Real.sqrt q) hq N u) id Radial.life (fun φ r => J N φ (u,r))=_
    rw [hk]
    apply diskGaussJoint_map_radial hs.2.1 a q C (fun φ => (hJ N φ).comp (measurable_const.prodMk measurable_id))
    intro φ
    exact hI N u hu Ω P F X B (he.symm ▸ hs) (he.symm ▸ hLaw) hc φ (I φ) (by simpa only [he] using hLim φ)
  refine ⟨L,hL,?_,hAgree⟩
  intro a ha
  obtain ⟨Q,I,hQ,hLaw,hLim,hG,hCouple,hAbs⟩ := exists_diskExperimentJoint (C := C) (b := b) hq ha
  rw [hAgree a ha RadialExperimentCode Q experimentFiltration _ _ hQ.radialSDE hLaw
    (fun p => decodeRadial_continuous p.2) I (fun φ => (hLim φ).2.2)]
  exact ⟨hCouple,hAbs⟩

end IGBlueprint.Lib.N21_1Pair
