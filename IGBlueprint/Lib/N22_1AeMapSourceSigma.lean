import IGBlueprint.Lib.N22_1AeMapSigmaFinite
import IGBlueprint.Lib.N21_2GoodCode

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 N21_2

/-- Arbitrary predicates descend from a sigma-finite standard-Borel
source, even when forgetting its height gives an infinite marginal
which is not sigma-finite. -/
theorem ae_map_pred_source_sigmaFinite {Ω X : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableEq X]
    {P : Measure Ω} [SigmaFinite P] {f : Ω→X} (hf : Measurable f)
    {p : X→Prop} (h : ∀ᵐ ω∂P,p (f ω)) : ∀ᵐ x∂P.map f,p x := by
  let Q (n : ℕ) := P.restrict (disjointed (spanningSets P) n)
  haveI hQ (n : ℕ) : IsFiniteMeasure (Q n) := isFiniteMeasure_restrict.2
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top _ _)).ne
  have he : Measure.sum Q=P := sum_restrict_disjointed_spanningSets P P
  have hEach (n : ℕ) : ∀ᵐ x∂(Q n).map f,p x := by
    haveI : IsFiniteMeasure ((Q n).map f) := Measure.isFiniteMeasure_map (Q n) f
    exact ae_map_pred_sigmaFinite hf (ae_restrict_of_ae h)
  rw [←he,Measure.map_sum hf.aemeasurable]
  exact Measure.ae_sum_iff.2 hEach

/-- The continuous-ray coding permits arbitrary assertions on the
ray marginal of an absolute intensity. -/
theorem ae_map_continuous_ray_sigmaFinite {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [SigmaFinite P]
    {R : Ω→PlaneRay} (hR : AEMeasurable R P) (hc : ∀ᵐ x∂P,R x∈planeCont)
    {A : PlaneRay→Prop} (hA : ∀ᵐ x∂P,A (R x)) : ∀ᵐ e∂P.map R,A e := by
  let R' := hR.mk R
  have hR' := hR.measurable_mk
  have h := ae_map_pred_source_sigmaFinite (measurable_encodePlane.comp hR') (p:=A∘decodePlane)
    (by
      filter_upwards [hA,hc,hR.ae_eq_mk] with x hx hcx he
      change R x=R' x at he
      rw [show (A∘decodePlane) ((encodePlane∘R') x)=A (decodePlane (encodePlane (R x))) from by rw [Function.comp_apply,Function.comp_apply,←he],
        decodePlane_encode hcx]
      exact hx)
  have he : P.map (encodePlane∘R')=(P.map R).map encodePlane := by
    rw [←Measure.map_map measurable_encodePlane hR',Measure.map_congr hR.ae_eq_mk.symm]
  rw [he] at h
  have hC := (ae_map_iff hR measurableSet_planeCont).2 hc
  filter_upwards [ae_of_ae_map measurable_encodePlane.aemeasurable h,hC] with e he hc
  change A (decodePlane (encodePlane e)) at he
  rwa [decodePlane_encode hc] at he

end IGBlueprint.Lib.N22_1
