import IGBlueprint.Lib.N22_1StationaryGapKernel
import IGBlueprint.Lib.N22_1StationaryCoupling
import IGBlueprint.Lib.N22_1IntensityContract

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- Arbitrarily long genuine Brownian restarts force the joint intensity
of the center and the sided gap to be the stationary product. -/
theorem stationary_absolute_gap {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {q ρ μ : ℝ} (hq : 0<q) (hρ : -2<ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0)
    {C X : Ω→ℝ} (hC : Measurable C) (hX : Measurable X)
    (hvol : P.map C=volume) (c₀ : ℝ)
    (hCut : ∀ d : ℝ≥0, ∃ (C₀ : Ω→ℝ) (H : Ω→CPath) (G : Ω→Angle),
      Measurable C₀ ∧ Measurable H ∧
      P.map (fun ω=>(C₀ ω,H ω))=volume.prod W ∧
      (∀ᵐ ω∂P,C ω=C₀ ω+c₀*canonBM0 d (H ω)) ∧
      (∀ᵐ ω∂P,GoodGap q ρ μ (G ω 0) (fun t=>canonBM0 t (H ω)) (G ω) ∧
        X ω=G ω d)) :
    P.map (fun ω=>(C ω,X ω))=volume.prod (gapLaw q ρ μ) := by
  let π₀ := gapLaw q ρ μ
  letI : IsProbabilityMeasure π₀ := (gapLaw_probability hq hρ).1
  have hRange : ∀ᵐ z∂π₀,z∈Icc 0 (2*π) := by
    have h := (gapLaw_probability (μ:=μ) hq hρ).2
    exact (ae_iff.2 h).mono fun z hz=>Ioo_subset_Icc_self hz
  have hDecay : Tendsto (fun d : ℝ=>Real.exp (-((ρ+2)/4)*d)*(2*π)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -((ρ+2)/4)<0))).mul_const (2*π)
    simpa only [zero_mul,Function.comp_def,id_eq] using h
  have hCouple (n : ℕ) : ∃ Q : Measure (ℝ×ℝ×ℝ),
      Q.map (fun z=>(z.1,z.2.1))=P.map (fun ω=>(C ω,X ω)) ∧
      Q.map (fun z=>(z.1,z.2.2))=volume.prod π₀ ∧
      ∀ᵐ z∂Q,|z.2.1-z.2.2|≤1/((n:ℝ)+1) := by
    obtain ⟨R,hR⟩ := eventually_atTop.1 (hDecay.eventually
      (Iio_mem_nhds (by positivity : (0:ℝ)<1/((n:ℝ)+1))))
    let d := (max 0 R).toNNReal
    have hd : R≤(d:ℝ) := by
      rw [Real.coe_toNNReal _ (le_max_left _ _)]
      exact le_max_right _ _
    obtain ⟨C₀,H,G,hC₀,hH,hJoint,hShift,hG⟩ := hCut d
    have hHm : ∀ᵐ ω∂P,canonBM0 0 (H ω)=0 :=
      ae_of_all _ fun ω=>canonBM0_zero _
    let g (z : CPath×ℝ) := gapPath q ρ μ z.2 canonBM0 z.1 d
    have hg : Measurable g := (measurable_gapPath2 (μ:=μ) (q:=q)
      measurable_canonBM0 continuous_canonBM0 hq hρ d).comp measurable_swap
    have hπ : (W.prod π₀).map g=π₀ := by
      let f (z : ℝ×CPath) := gapPath q ρ μ z.1 canonBM0 z.2 d
      have hf : Measurable f := measurable_gapPath2 (μ:=μ) (q:=q)
        measurable_canonBM0 continuous_canonBM0 hq hρ d
      calc
        (W.prod π₀).map g=((W.prod π₀).map Prod.swap).map f :=
          (Measure.map_map hf measurable_swap).symm
        _=(π₀.prod W).map f := by rw [Measure.prod_swap]
        _=π₀ := stationary_gap_kernel hq hρ hW hW0 d
    have hEvent : ∀ᵐ z∂P.prod π₀,(z.2,H z.1)∈canonicalGapEvent q ρ μ := by
      have hs := measurableSet_canonicalGapEvent (μ:=μ) hq hρ
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (hs
        ((measurable_snd).prodMk (hH.comp measurable_fst)))).2
      apply (Measure.ae_ae_comm (hs
        ((measurable_snd).prodMk (hH.comp measurable_fst)))).2
      filter_upwards [hRange] with z hz
      have hw : ∀ᵐ w∂W,(z,w)∈canonicalGapEvent q ρ μ := by
        filter_upwards [ae_fin_eq (q:=q) (μ:=μ) hW measurable_canonBM0 continuous_canonBM0 hρ hz] with w hw
        have hh := goodGap_gapPath continuous_canonBM0 hρ hw.1 hw.2
        exact ⟨hw.1,fun r=>hh.2.2.2 (r:ℝ).toNNReal⟩
      have hj : ∀ᵐ y∂(volume : Measure ℝ).prod W,(z,y.2)∈canonicalGapEvent q ρ μ :=
        Measure.quasiMeasurePreserving_snd.ae hw
      rw [←hJoint] at hj
      exact ae_of_ae_map (hC₀.prodMk hH).aemeasurable hj
    have hclose : ∀ᵐ z∂P.prod π₀,|X z.1-g (H z.1,z.2)|≤1/((n:ℝ)+1) := by
      filter_upwards [hEvent,Measure.quasiMeasurePreserving_fst.ae hG,
        Measure.quasiMeasurePreserving_fst.ae hHm] with z he hGz h0
      have hY := goodGap_of_canonicalGapEvent hρ he
      have hx := gapEq_of_goodGap hGz.1 h0
      have hy := gapEq_of_goodGap hY h0
      have hc := GapContraction.gapContraction q ρ μ hρ.le _ _ _ hx hy 0 d bot_le
      simp only [NNReal.coe_zero,sub_zero] at hc
      have hDist : |G z.1 0-gapPath q ρ μ z.2 canonBM0 (H z.1) 0|≤2*π :=
        abs_le.2 ⟨by linarith [(hGz.1.2.1 0).1,(hY.2.1 0).2],
          by linarith [(hGz.1.2.1 0).2,(hY.2.1 0).1]⟩
      rw [hGz.2]
      exact (hc.trans (mul_le_mul_of_nonneg_left hDist (Real.exp_pos _).le)).trans
        (le_of_lt (hR _ hd))
    exact stationary_gap_coupling hC₀ hC hX hH hJoint
      ((measurable_canonBM0 d).const_mul c₀)
      hShift hg hπ hclose
  choose Q hQ hπ hclose using hCouple
  apply intensity_eq_product_of_close _ Q hQ hπ hclose
  rw [Measure.map_map measurable_fst (hC.prodMk hX)]
  exact hvol

end IGBlueprint.Lib.N22_1
