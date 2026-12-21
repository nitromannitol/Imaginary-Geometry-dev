import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N25_2Far

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin MarkovZB MarkovHarm

/-- The quantitative variation estimate also holds for zero-trace
shifts that reach the flat boundary. The genuine Dirichlet gradient
limit determines the energy, and the limiting Cameron–Martin density
converges on every fixed measurable observation event. -/
theorem tv_shift_limW {W : Window} (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→Fld W}
    (hh : IsZeroBoundaryGFF W h P) {g : ℂ→ℝ} (hg : LocallyIntegrableOn g (points W))
    (f : ℕ→zsSub (W:Set ℂ)) (v : GradSpace (W:Set ℂ))
    (hfv : Tendsto (fun n=>gradFeat (W:Set ℂ) (f n).1) atTop (𝓝 v))
    (hfg : ∀ φ : Test W,Tendsto (fun n=>∫ z,(f n).1 z*φ z) atTop (𝓝 (∫ z,g z*φ z))) :
    tv ((P.map h).map (·+regular W g)) (P.map h)≤Real.sqrt (Real.exp (‖v‖^2)-1) := by
  let X : Test W→Ω→ℝ := fun φ ω=>h ω φ
  have hX : IsZBGFFProcess W X P := hh.process
  let σ : ℕ→Test W→₀ℝ := fun n=>MQ.cmSigma (f n)
  have hc : Tendsto (fun p : ℕ×ℕ=>cov[CameronMartin.comb X (σ p.1),CameronMartin.comb X (σ p.2);P]) atTop (𝓝 (‖v‖^2)) := by
    have he (p : ℕ×ℕ) : cov[CameronMartin.comb X (σ p.1),CameronMartin.comb X (σ p.2);P]=
        ⟪gradFeat (W:Set ℂ) (f p.1).1,gradFeat (W:Set ℂ) (f p.2).1⟫ := by
      rw [show σ p.1=MQ.cmSigma (f p.1) from rfl,show σ p.2=MQ.cmSigma (f p.2) from rfl,
        N4_1.comb_cmSigmaW,N4_1.comb_cmSigmaW,hX.covariance_eq,zeroGFFTestCov_eq_inner hadm,
        MQ.zbRiesz_cmTestOn_mq hadm,MQ.zbRiesz_cmTestOn_mq hadm]
    simp only [he,←real_inner_self_eq_norm_sq]
    rw [←prod_atTop_atTop_eq]
    exact (hfv.comp tendsto_fst).inner (hfv.comp tendsto_snd)
  have hm (φ : Test W) : Tendsto (fun n=>covShift X P (σ n) φ) atTop (𝓝 (∫ z,g z*φ z)) := by
    simpa only [σ,MQ.covShift_cmSigma hadm hne hX] using hfg φ
  obtain ⟨D,hDm,hD0,hD2,hDL,hLim⟩ := GaussCM.exists_L2_limit hX.gaussian hX.measurable hX.centered σ (‖v‖^2) hc
  obtain ⟨hDi,hDlaw⟩ := GaussCM.density_of_limit hX.gaussian hX.measurable hX.centered σ
    (fun φ=>∫ z,g z*φ z) hm D hDm hD0 hD2 hLim
  let μ := P.map h
  let ν := μ.map (·+regular W g)
  let νn (n : ℕ) := μ.map (·+regular W (f n).1)
  have hEv (w : ℂ→ℝ) (hw : LocallyIntegrableOn w (points W)) :
      ((P.map h).map (·+regular W w)).map N25_2.ev=P.map (fun ω j=>X j ω+∫ x,w x*j x) := by
    have hadd := N25_2.measurable_add_fld (regular W w)
    rw [Measure.map_map N25_2.measurable_ev hadd,Measure.map_map (N25_2.measurable_ev.comp hadd) hh.measurable]
    congr 1
    funext ω j
    show h ω j+regular W w j=X j ω+∫ x,w x*j x
    rw [N25_2.regular_apply hw]
  have hPath : Measurable (fun ω (j : Test W)=>X j ω) := N25_2.measurable_ev.comp hh.measurable
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hh.measurable.aemeasurable).2 inferInstance
  haveI (n : ℕ) : IsProbabilityMeasure (νn n) := (Measure.isProbabilityMeasure_map_iff (N25_2.measurable_add_fld _).aemeasurable).2 inferInstance
  apply N25_2.tv_le
  rintro A ⟨B,hB,rfl⟩
  let S := (fun ω (j : Test W)=>X j ω) ⁻¹' B
  have hS : MeasurableSet S := hPath hB
  have hN : (ν (N25_2.ev ⁻¹' B)).toReal=∫ ω in S,D ω∂P := by
    have he : ν (N25_2.ev ⁻¹' B)=∫⁻ ω in S,ENNReal.ofReal (D ω)∂P := by
      rw [←Measure.map_apply N25_2.measurable_ev hB,hEv g hg,←hDlaw,Measure.map_apply hPath hB,withDensity_apply _ hS]
    rw [he,←ofReal_integral_eq_lintegral_ofReal hDi.integrableOn (ae_restrict_of_ae hD0),ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae (ae_restrict_of_ae hD0)
  have hNn (n : ℕ) : (νn n (N25_2.ev ⁻¹' B)).toReal=∫ ω in S,tiltDensity X P (σ n) ω∂P := by
    have hloc : LocallyIntegrableOn (f n).1 (points W) := (f n).2.1.continuous.locallyIntegrable.locallyIntegrableOn _
    have hcm := MQ.map_tiltMeasure_cmSigma hadm hne hX (f n)
    have he : νn n (N25_2.ev ⁻¹' B)=∫⁻ ω in S,ENNReal.ofReal (tiltDensity X P (σ n) ω)∂P := by
      rw [←Measure.map_apply N25_2.measurable_ev hB,hEv _ hloc,←hcm,Measure.map_apply hPath hB,tiltMeasure,withDensity_apply _ hS]
    have hInt := (tiltDensity_integral hX.gaussian hX.measurable hX.centered (σ n)).1
    have hNon : ∀ ω,0≤tiltDensity X P (σ n) ω := fun _=>Real.exp_nonneg _
    rw [he,←ofReal_integral_eq_lintegral_ofReal hInt.integrableOn (ae_of_all _ hNon),ENNReal.toReal_ofReal]
    exact setIntegral_nonneg hS fun ω _=>hNon ω
  have hT : Tendsto (fun n=>(νn n (N25_2.ev ⁻¹' B)).toReal) atTop (𝓝 ((ν (N25_2.ev ⁻¹' B)).toReal)) := by
    simp only [hNn,hN]
    have he := hLim (S.indicator (fun _=>1)) (measurable_const.indicator hS) ⟨1,fun ω=>by by_cases hω : ω∈S <;> simp [hω]⟩
    have hInd (D : Ω→ℝ) : (fun ω=>S.indicator (fun _=> (1:ℝ)) ω*D ω) = S.indicator D := by
      funext ω
      by_cases hω : ω∈S <;> simp [hω]
    simpa only [hInd,integral_indicator hS] using he
  have hEnergy : Tendsto (fun n=>dirichletEnergyOn (W:Set ℂ) (f n).1) atTop (𝓝 (‖v‖^2)) := by
    have hV := isDNSpace_zeroSpace (points W)
    have he (n : ℕ) : ‖gradFeat (W:Set ℂ) (f n).1‖^2=dirichletEnergyOn (W:Set ℂ) (f n).1 :=
      norm_gradFeat_sq (hV.smooth _ (f n).2) (hV.energy _ (f n).2)
    simpa only [←he] using hfv.norm.pow 2
  have hLimit := ((Real.continuous_sqrt.continuousAt.tendsto.comp
    ((Real.continuous_exp.continuousAt.tendsto.comp hEnergy).sub_const 1)))
  exact le_of_tendsto_of_tendsto ((hT.sub_const _).abs) hLimit (Eventually.of_forall fun n=>
    (N25_2.le_tv (N25_2.measurable_ev hB)).trans (N25_2.tv_shift_zb hadm hne hh (f n)))

end IGBlueprint.Lib.N28_2
