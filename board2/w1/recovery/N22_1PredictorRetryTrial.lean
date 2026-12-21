import IGBlueprint.Lib.N22_1GroundedPredictor
import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1CommonPredictor
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N22_1PlanePredictorTransport
import IGBlueprint.Lib.N22_1PlaneAmbientIso
import IGBlueprint.Lib.N22_1KnownTilt
import IGBlueprint.Lib.N22_1GivenIntensity

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier

/-- A proper harmonic mean has the same predictor limit as its test
value whenever the residual energy stays inside the open harmonic region. -/
theorem harmonic_predictor_limit {U O : Window} (hU : ZBAdmissible U)
    (hUne : (points U).Nonempty) (hOU : insideCompactly O U)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m) {B : Set ℂ} (hBO : B⊆points O)
    (φ : Test U) (hφ : tsupport φ⊆points O)
    (χ : ℕ→Test U) (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure U (zeroSpace U)} (hw : w∈supportedEnergy U B)
    (hχ : Tendsto (fun n=>ambientVector U (χ n)) atTop (𝓝 (ambientVector U φ-w))) :
    Tendsto (fun n=>against m (χ n)) atTop (𝓝 (against m φ)) := by
  obtain ⟨f,hf,hfm⟩ := N25_2.exists_cutoff hOU.1 hOU.2 hm
  let F : zsSub U := ⟨f,hf⟩
  let S := cmTestOn F
  have hS : (S:ℂ→ℝ)=negLap f := by
    funext z
    rw [cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (F.2.1.of_le (by simp))]
    rfl
  have hSzero : Disjoint (tsupport S) B := by
    apply Set.disjoint_left.2
    intro z hz hzb
    obtain ⟨y,hy,hys⟩ := mem_closure_iff_nhds.1 hz _ (O.isOpen.mem_nhds (hBO hzb))
    apply hys
    have hNear : ∀ᶠ v in 𝓝 y,v∈points O := O.isOpen.mem_nhds hy
    have he : f=ᶠ[𝓝 y] m := hNear.mono (fun v hv=>hfm v hv)
    have hH := (InnerProductSpace.harmonicAt_congr_nhds he).2 (hm y (hOU.2 (subset_closure hy)))
    rw [show S y=negLap f y from congrFun hS y,negLap_eq_at hH.1,hH.2.eq_of_nhds]
    simp
  have hG := grounded_predictor_limit hU (le_rfl : U≤U) hUne S φ hSzero χ hw hχ
  have he (ψ : Test U) (hψ : tsupport ψ⊆points O) : greenCov (points U) S ψ=against m ψ := by
    rw [hS,show f=F.1 from rfl,ambient_green_laplacian hU le_rfl F ψ]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change f z*ψ z=m z*ψ z
      by_cases hz : z∈points O
      · rw [hfm z hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hψ h)),mul_zero,mul_zero]
  rw [he φ hφ] at hG
  exact hG.congr' (Eventually.of_forall fun n=>he (χ n) (hχO n))

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 LQGMetric

/-- A common sequence of test evaluations of fixed mass has a Borel
reader which also reads the unpinned real translate on every section
where its pinned predictor limit exists. -/
theorem common_shift_predictor_read {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {Y : Window} {H : Ω→Fld Y} {G : Ξ→Fld Y}
    (φ : ℕ→Test Y) (k : ℝ) (hφ : ∀ n,mass (φ n)=k)
    (a b : ℕ→ℝ) {X : Ω→ℝ} {Z : Ξ→ℝ} (m n : ℝ)
    (hX : TendstoInMeasure P (fun i ω=>H ω (φ i)-a i) atTop X)
    (hZ : TendstoInMeasure Q (fun i ω=>G ω (φ i)-b i) atTop Z)
    (hd : Tendsto (fun i=>b i-a i) atTop (𝓝 (n-m))) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      (∀ᵐ ω∂P,∀ c,r (shift (H ω) c)=X ω+m+k*c) ∧
      (∀ᵐ ω∂Q,r (G ω)=Z ω+n) := by
  obtain ⟨s,hs,hS⟩ := hX.exists_seq_tendsto_ae
  obtain ⟨t,ht,hT⟩ := (hZ.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  let q := s ∘ t
  let r (y : Fld Y) := limUnder atTop (fun i=>y (φ (q i))-a (q i))+m
  have hr : Measurable r := ((StronglyMeasurable.limUnder fun i=>
    ((measurable_distOn_apply (φ (q i))).sub_const (a (q i))).stronglyMeasurable).measurable).add_const _
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [hS] with ω hω
    intro c
    have h := (hω.comp ht.tendsto_atTop).add_const (k*c)
    have he : Tendsto (fun i=>shift (H ω) c (φ (q i))-a (q i)) atTop (𝓝 (X ω+k*c)) := by
      convert h using 1
      funext i
      rw [shift_apply_window,hφ]
      change H ω (φ (q i))+c*k-a (q i)=(H ω (φ (q i))-a (q i))+k*c
      ring
    dsimp [r]
    rw [he.limUnder_eq]
    ring
  · filter_upwards [hT] with ω hω
    have h := hω.add (hd.comp (hs.tendsto_atTop.comp ht.tendsto_atTop))
    have he : Tendsto (fun i=>G ω (φ (q i))-a (q i)) atTop (𝓝 (Z ω+(n-m))) := by
      convert h using 1
      funext i
      change G ω (φ (q i))-a (q i)=
        (G ω (φ (q i))-b (q i))+(b (q i)-a (q i))
      ring
    dsimp [r]
    rw [he.limUnder_eq]
    ring

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open SupercriticalConformalCovariance.Markov
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2AmbientCov

/-- The genuine full ambient Riesz vector is linear on plane tests,
even for tests crossing the removed set. -/
def plane_ambientVectorLin {V : Window} (hV : ZBAdmissible V) (hVne : (points V).Nonempty) :
    PlaneTest→ₗ[ℝ] gradClosure V (zeroSpace V) where
  toFun := ambientVector V
  map_add' φ ψ := by
    obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
    letI := hP
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left]
    refine (denseRange_gradLin V).induction_on v ?_ fun f=>?_
    · exact isClosed_eq (continuous_const.inner continuous_id) ((continuous_const.inner continuous_id).add (continuous_const.inner continuous_id))
    · change ⟪ambientRiesz V (φ+ψ),gradFeat V f⟫=
        ⟪ambientRiesz V φ,gradFeat V f⟫+⟪ambientRiesz V ψ,gradFeat V f⟫
      rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2]
      change (∫ z,(φ z+ψ z)*f.1 z)=(∫ z,φ z*f.1 z)+∫ z,ψ z*f.1 z
      rw [show (fun z=>(φ z+ψ z)*f.1 z)=(fun z=>φ z*f.1 z+ψ z*f.1 z) from funext fun z=>by ring,
        integral_add ((φ.continuous.mul f.2.1.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
          ((ψ.continuous.mul f.2.1.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right)]
  map_smul' c φ := by
    obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
    letI := hP
    apply ext_inner_right ℝ
    intro v
    rw [RingHom.id_apply,real_inner_smul_left]
    refine (denseRange_gradLin V).induction_on v ?_ fun f=>?_
    · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.mul (continuous_const.inner continuous_id))
    · change ⟪ambientRiesz V (c • φ),gradFeat V f⟫=c*⟪ambientRiesz V φ,gradFeat V f⟫
      rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2]
      change (∫ z,(c*φ z)*f.1 z)=c*∫ z,φ z*f.1 z
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by ring

/-- Restore the observed pin to a mean-zero whole-plane predictor.
The corresponding completed proper predictor converges with the
original ambient test, including its nonzero mass. -/
theorem plane_predictor_restore_pin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {V A : Window} (hV : ZBAdmissible V) (hVne : (points V).Nonempty) (hAV : A≤V)
    (α : PlaneTest) (hα : mass α=1) (φ : PlaneTest) (χ : ℕ→TestC0)
    (w : gradClosure A (zeroSpace A))
    (hLim : Tendsto (fun n=>(memLp_pair hh (χ n)).toLp (pairProc h (χ n))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-cmIso hh A w))) :
    Tendsto (fun n=>ambientVector V ((χ n).1+mass φ • α)) atTop (𝓝 (ambientVector V φ-inclEnergy hAV w)) := by
  have h := plane_predictor_to_proper hh hV hVne hAV (pinZeroTest α hα φ) χ w hLim
  let L := plane_ambientVectorLin hV hVne
  have h' := h.add (tendsto_const_nhds (x:=L (mass φ • α)))
  change Tendsto (fun n=>L (χ n).1+L (mass φ • α)) atTop
    (𝓝 (L (φ-mass φ • α)-inclEnergy hAV w+L (mass φ • α))) at h'
  simp only [map_sub] at h'
  rw [sub_right_comm (L φ) (L (mass φ • α)) (inclEnergy hAV w),sub_add_cancel] at h'
  simp_rw [←map_add] at h'
  exact h'

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Normalize the tilted conditional measure on precisely the records
where its weight is positive and finite. A default Markov kernel on
null records makes the result globally measurable. -/
theorem given_intensity_tilt_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K)
    {d : Y→ℝ≥0∞} (hd : Measurable d)
    (hN : ∀ᵐ z∂P.map H,(∫⁻ y,d y∂K z)≠0 ∧ (∫⁻ y,d y∂K z)≠∞) :
    let N := fun z=>∫⁻ y,d y∂K z
    let Q := P.withDensity (d∘F)
    ∃ L : Kernel X Y,∃ _ : IsMarkovKernel L,
      Q.map H=(P.map H).withDensity N ∧ Given Q H F L ∧
      ∀ᵐ z∂P.map H,(K z).withDensity d=N z • L z := by
  intro N Q
  have hNm : Measurable N := hd.lintegral_kernel
  let A := {z | N z≠0 ∧ N z≠∞}
  have hA : MeasurableSet A := (measurableSet_ne hNm measurable_const).inter (measurableSet_ne hNm measurable_const)
  have hD : Measurable (Function.uncurry fun z y=>d y/N z) :=
    (hd.comp measurable_snd).div (hNm.comp measurable_fst)
  let J := K.withDensity (fun z y=>d y/N z)
  let L := Kernel.piecewise hA J K
  haveI : IsMarkovKernel L := by
    constructor
    intro z
    rw [Kernel.piecewise_apply]
    split_ifs with hz
    · constructor
      change J z univ=1
      rw [Kernel.withDensity_apply _ hD,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' (N z)⁻¹ d (ENNReal.inv_ne_top.2 hz.1)]
      exact ENNReal.mul_inv_cancel hz.1 hz.2
    · infer_instance
  have he : ∀ᵐ z∂P.map H,(K z).withDensity d=N z • L z := by
    filter_upwards [hN] with z hz
    rw [Kernel.piecewise_apply,if_pos (show z∈A from hz)]
    ext B hB
    rw [Measure.smul_apply,Kernel.withDensity_apply _ hD,withDensity_apply _ hB,withDensity_apply _ hB]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' (N z)⁻¹ d (ENNReal.inv_ne_top.2 hz.1),smul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel hz.1 hz.2,one_mul]
  obtain ⟨hQmap,hGiven⟩ := given_known_tilt hH hF (given_sigmaFinite_pair hH hF h) hd hNm he
  exact ⟨L,inferInstance,hQmap,hGiven,he⟩

end IGBlueprint.Lib.N22_1
end
