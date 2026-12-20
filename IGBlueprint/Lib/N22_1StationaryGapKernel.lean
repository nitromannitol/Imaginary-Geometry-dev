import IGBlueprint.Lib.N20_0Noise
import IGBlueprint.Lib.N20_0GapInvariant
import IGBlueprint.Lib.N20_0RandomGap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- Starting the canonical sided gap solver from the stationary density,
independently of a Brownian sample, preserves that density. -/
theorem stationary_gap_kernel {q ρ μ : ℝ} (hq : 0<q) (hρ : -2<ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) (t : ℝ≥0) :
    ((gapLaw q ρ μ).prod W).map (fun z=>gapPath q ρ μ z.1 canonBM0 z.2 t)=gapLaw q ρ μ := by
  obtain ⟨P,hP,hB⟩ := exists_bilateral_wiener
  letI := hP
  let B := bilateralNoise
  have hBm (s : ℝ) : Measurable (B s) := measurable_bilateralNoise s
  have hBc (ω : CPath×CPath) : Continuous (fun s=>B s ω) := continuous_bilateralNoise ω
  let C := entranceFuture B 0
  have hC := isBrownianReal_entranceFuture hB 0
  have hCm (u : ℝ≥0) : Measurable (C u) := (hBm _).sub (hBm _)
  have hCc (ω : CPath×CPath) : Continuous (C · ω) :=
    ((hBc ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hC0 (ω : CPath×CPath) : C 0 ω=0 := by simp [C,entranceFuture]
  let H := toCPath C hCc
  have hHm := measurable_toCPath hCm hCc
  let Z (ω : CPath×CPath) := entranceGap q ρ μ B ω 0
  have hZm : Measurable Z := (measurable_pi_apply 0).comp (measurable_entranceGap hρ hBm hBc)
  have hI₀ := indep_entranceGap_future (q:=q) (μ:=μ) hρ hBm hBc hB 0
  have hI : IndepFun Z H P := by
    let m : MeasurableSpace (CPath×CPath) := observed (fun ω t=>C t ω)
    have ho : @Measurable (CPath×CPath) CPath m _ H := by
      letI : MeasurableSpace (CPath×CPath) := m
      have hm : Measurable (fun ω t=>C t ω) := Measurable.of_comap_le le_rfl
      exact measurable_toCPath (fun u=>(measurable_pi_apply u).comp hm) hCc
    rw [IndepFun_iff_Indep] at hI₀ ⊢
    exact indep_of_indep_of_le_right hI₀ ho.comap_le
  have hCanon (u : ℝ≥0) (ω : CPath×CPath) : canonBM0 u (H ω)=C u ω := by
    change C u ω-C 0 ω=_
    rw [hC0,sub_zero]
  have hHw : P.map H=W := by
    apply map_val_injective_rs
    rw [Measure.map_map measurable_subtype_coe hHm]
    change P.map (fun ω t=>C t ω)=W.map Subtype.val
    have hWe : (fun w t=>canonBM0 t w)=ᵐ[W] Subtype.val := by
      filter_upwards [hW0] with w hw
      funext u
      simp [canonBM0,canonBM,hw]
    calc
      P.map (fun ω t=>C t ω)=W.map (fun w t=>canonBM0 t w) :=
        by
          have hmC : Measurable (fun ω t=>C t ω) := Measurable.of_eval hCm
          have hmW : Measurable (fun w t=>canonBM0 t w) := Measurable.of_eval measurable_canonBM0
          have hc := isProjectiveLimit_map (P:=P) hmC.aemeasurable
          have hw := isProjectiveLimit_map (P:=W) hmW.aemeasurable
          have hEq (I : Finset ℝ≥0) : P.map (fun ω=>I.restrict (C · ω))=
              W.map (fun w=>I.restrict (canonBM0 · w)) :=
            ((hC.toIsPreBrownianReal.hasLaw I).map_eq).trans ((hW.toIsPreBrownianReal.hasLaw I).map_eq).symm
          simp_rw [hEq] at hc
          exact hc.unique hw
      _=W.map Subtype.val := Measure.map_congr hWe
  have hB0 (ω : CPath×CPath) : B 0 ω=0 := by simp [B,bilateralNoise,canonBM0]
  have hZlaw : P.map Z=gapLaw q ρ μ := map_entranceGap_eq_gapLaw hq hρ hBm hBc hB hB0 0
  have hPair : P.map (fun ω=>(Z ω,H ω))=(gapLaw q ρ μ).prod W := by
    rw [←hZlaw,←hHw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hHm.aemeasurable).1 hI
  have hGood := ae_goodGap_indep (μ:=μ) hq hρ hZm hHm hI
    ((ae_entranceGap_uniform (q:=q) (μ:=μ) hρ hBm hBc hB).mono fun ω h=>h.2.1 (0:ℝ))
    (hHw.symm ▸ hW)
  have hRef := ae_entranceGap_goodFrom (μ:=μ) hq hρ hBm hBc hB 0
  have he : ∀ᵐ ω∂P,gapPath q ρ μ (Z ω) canonBM0 (H ω) t=entranceGap q ρ μ B ω t := by
    filter_upwards [hGood,hRef] with ω hω hr
    have hc : (fun u=>canonBM0 u (H ω))=fun u=>C u ω := funext fun u=>hCanon u ω
    rw [hc] at hω
    have hx := N20_0.gapEq_of_goodGap hω (hC0 ω)
    have hy := N20_0.gapEq_of_goodGap hr (hC0 ω)
    have h0 : gapPath q ρ μ (Z ω) canonBM0 (H ω) 0=Z ω := by
      simpa [hC0,cotInt_zero] using hω.2.2.2 0
    have hd := GapContraction.gapContraction q ρ μ hρ.le _ _ _ hx hy 0 t bot_le
    have h00 : gapPath q ρ μ (Z ω) canonBM0 (H ω) 0=entranceGap q ρ μ B ω (0+(0:ℝ≥0)) := by simpa [Z] using h0
    rw [h00,sub_self,abs_zero,mul_zero] at hd
    exact sub_eq_zero.1 (by simpa using abs_eq_zero.1 (le_antisymm hd (abs_nonneg _)))
  have hm := measurable_gapPath2 (μ:=μ) (q:=q) measurable_canonBM0 continuous_canonBM0 hq hρ t
  rw [←hPair,Measure.map_map hm (hZm.prodMk hHm)]
  change P.map (fun ω=>gapPath q ρ μ (Z ω) canonBM0 (H ω) t)=_
  rw [Measure.map_congr he]
  exact map_entranceGap_eq_gapLaw hq hρ hBm hBc hB hB0 t

end IGBlueprint.Lib.N22_1
