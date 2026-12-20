import IGBlueprint.Lib.N20_0RandomGap
import IGBlueprint.Lib.N20_0PastNoise
import IGBlueprint.Lib.RadTransfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 QuantumZipper.RS RadTransfer

/-- Read the actual continuous future path of an independent bilateral
Brownian motion, starting at a measurable time of the original sample. -/
theorem random_future_cpath {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [SigmaFinite P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {B : ℝ→Ξ→ℝ} (hBm : ∀ t,Measurable (B t))
    (hBc : ∀ w,Continuous (fun t=>B t w))
    (hB : ∀ n,IsBrownianReal (entranceIncrement B n) Q)
    {τ : Ω→ℝ} (hτ : Measurable τ) :
    ∃ W : Measure CPath,∃ _ : IsProbabilityMeasure W,∃ H : Ω×Ξ→CPath,
      Measurable H ∧ IsBrownianReal canonBM0 W ∧
      (∀ z u,canonBM0 u (H z)=entranceFuture B (τ z.1) u z.2) ∧
      (P.prod Q).map (fun z=>(z.1,H z))=P.prod W := by
  let C (s : ℝ) := entranceFuture B s
  have hCc (s : ℝ) (w : Ξ) : Continuous (C s · w) :=
    ((hBc w).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let F (s : ℝ) := toCPath (C s) (hCc s)
  have hFm (s : ℝ) : Measurable (F s) := measurable_toCPath
    (fun u=>(hBm _).sub (hBm _)) (hCc s)
  let W := Q.map (F 0)
  haveI : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff (hFm 0).aemeasurable).2 inferInstance
  have hcanon (s : ℝ) (w : Ξ) (u : ℝ≥0) : canonBM0 u (F s w)=C s u w := by
    change C s u w-C s 0 w=_
    simp [C,entranceFuture]
  have hW : IsBrownianReal canonBM0 W := by
    have hzero : ∀ᵐ w∂W,w.1 0=0 :=
      (ae_map_iff (hFm 0).aemeasurable (measurableSet_eq_fun (measurable_canonBM 0) measurable_const)).2
        (ae_of_all _ fun w=>by change C 0 0 w=0; simp [C,entranceFuture])
    have hc := isBrownianReal_canonBM (isBrownianReal_entranceFuture hB 0).toIsPreBrownianReal
      (fun u=>(hBm _).sub (hBm _)) (hCc 0)
    refine ⟨hc.toIsPreBrownianReal.congr fun u=>?_,ae_of_all _ continuous_canonBM0⟩
    filter_upwards [hzero] with w hw
    simp [canonBM,canonBM0,hw]
  have hFconst (s : ℝ) : Q.map (F s)=W := by
    apply map_val_injective_rs
    rw [Measure.map_map measurable_subtype_coe (hFm s),show W=Q.map (F 0) from rfl,
      Measure.map_map measurable_subtype_coe (hFm 0)]
    exact QuantumZipper.GermZeroOne.map_path_eq_of_isPreBrownianReal
      (isBrownianReal_entranceFuture hB s).toIsPreBrownianReal
      (isBrownianReal_entranceFuture hB 0).toIsPreBrownianReal
      (fun u=>(hBm _).sub (hBm _)) (fun u=>(hBm _).sub (hBm _))
  let H (z : Ω×Ξ) := F (τ z.1) z.2
  have hjoint : Measurable (Function.uncurry B) := measurable_uncurry_of_continuous_of_measurable hBc hBm
  have hHm : Measurable H := by
    apply measurable_toCPath
    intro u
    exact (hjoint.comp ((((hτ.comp measurable_fst).add_const (u:ℝ)).prodMk measurable_snd))).sub
      (hjoint.comp ((hτ.comp measurable_fst).prodMk measurable_snd))
  refine ⟨W,inferInstance,H,hHm,hW,fun z u=>hcanon (τ z.1) z.2 u,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_fst.prodMk hHm)]
  change (∫⁻ z,(f ∘ fun a : Ω×Ξ=>(a.1,H a)) z ∂P.prod Q)=_
  rw [lintegral_prod _ (hf.comp (measurable_fst.prodMk hHm)).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ w,f (x,F (τ x) w)∂Q)=∫⁻ v,f (x,v)∂W
  rw [←hFconst (τ x)]
  exact (lintegral_map (show Measurable (fun v : CPath=>f (x,v)) from hf.comp measurable_prodMk_left) (hFm (τ x))).symm

end IGBlueprint.Lib.N22_1
