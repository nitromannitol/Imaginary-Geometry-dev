import IGBlueprint.Lib.N20_0PastNoise
import IGBlueprint.Lib.N20_0Restart
import IGBlueprint.Lib.N20_0SampleShift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0

/-- A random time determined by the original sample may be used to
start an entirely independent bilateral Brownian motion. The entire
future path remains independent of that original sample even for an
absolute sigma-finite intensity. -/
theorem random_bilateral_future_product {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [SigmaFinite P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {B : ℝ→Ξ→ℝ} (hBm : ∀ t,Measurable (B t))
    (hBc : ∀ w,Continuous (fun t=>B t w))
    (hB : ∀ n,IsBrownianReal (entranceIncrement B n) Q)
    {τ : Ω→ℝ} (hτ : Measurable τ) :
    (P.prod Q).map (fun z : Ω×Ξ=>(z.1,fun u : ℝ≥0=>entranceFuture B (τ z.1) u z.2))=
      P.prod (Q.map (fun w u=>entranceFuture B 0 u w)) := by
  let H (s : ℝ) (w : Ξ) (u : ℝ≥0) := entranceFuture B s u w
  have hBjoint : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hBc hBm
  have hH : Measurable (fun z : Ω×Ξ=>H (τ z.1) z.2) := by
    apply Measurable.of_eval
    intro u
    exact (hBjoint.comp ((((hτ.comp measurable_fst).add_const (u:ℝ)).prodMk measurable_snd))).sub
      (hBjoint.comp ((hτ.comp measurable_fst).prodMk measurable_snd))
  have hfixed (s : ℝ) : Q.map (H s)=Q.map (H 0) := by
    exact QuantumZipper.GermZeroOne.map_path_eq_of_isPreBrownianReal
      (isBrownianReal_entranceFuture hB s).toIsPreBrownianReal
      (isBrownianReal_entranceFuture hB 0).toIsPreBrownianReal
      (fun u=>(hBm _).sub (hBm _)) (fun u=>(hBm _).sub (hBm _))
  have hHfixed (s : ℝ) : Measurable (H s) := Measurable.of_eval fun u=>(hBm _).sub (hBm _)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_fst.prodMk hH),lintegral_prod _ (hf.comp (measurable_fst.prodMk hH)).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ w,f (x,H (τ x) w)∂Q)=∫⁻ v,f (x,v)∂Q.map (H 0)
  rw [←hfixed (τ x),lintegral_map (hf.comp measurable_prodMk_left) (hHfixed (τ x))]

end IGBlueprint.Lib.N22_1
