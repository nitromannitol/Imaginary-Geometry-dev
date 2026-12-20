import IGBlueprint.Lib.N22_1ExitClock
import IGBlueprint.Lib.N21_3CenterLift

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The two absolute angles have everywhere continuous measurable
versions adapted to the actual stopped capacity filtration. -/
theorem stopped_angles_read {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} (hR : Measurable R) (s : ℝ) (hGood : ∀ᵐ x∂P,R x∈planeCont) :
    let F₀ := absoluteExitFiltration P R hGood
    let F : Filtration ℝ≥0 mΩ :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let U (t : ℝ≥0) (x : Ω) := (planeContinuous (R x)).U (s+t)
    let X (t : ℝ≥0) (x : Ω) := (planeContinuous (R x)).X (s+t)
    StronglyAdapted F U ∧ StronglyAdapted F X ∧
      (∀ x,Continuous (U · x)) ∧ (∀ x,Continuous (X · x)) ∧
      ∀ᵐ x∂P,∀ t,U t x=(R x).U (s+t) ∧ X t x=(R x).X (s+t) := by
  intro F₀ F U X
  let e := planeContinuous∘R
  have he : Measurable e := measurable_planeContinuous.comp hR
  have hec (x : Ω) : e x∈planeCont := planeContinuous_cont _
  have hRe (t : ℝ≥0) : ∀ᵐ x∂P,
      (planeContinuous ((R x).absolute (s+t))).U (s+t)=U t x ∧
      (planeContinuous ((R x).absolute (s+t))).X (s+t)=X t x := by
    filter_upwards [hGood] with x hx
    have hc : (R x).absolute (s+t)∈planeCont :=
      ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),hx.1.2.comp (continuous_const.min continuous_id)⟩,
        hx.2.comp (continuous_const.min continuous_id)⟩
    rw [show planeContinuous ((R x).absolute (s+t))=(R x).absolute (s+t) from if_pos hc]
    simp [U,X,planeContinuous,hx,PlaneRay.absolute,Function.comp_apply]
  have hmU (t : ℝ≥0) : Measurable (U t) :=
    (measurable_planeEval he hec measurable_const).1
  have hmX (t : ℝ≥0) : Measurable (X t) :=
    (measurable_planeEval he hec measurable_const).2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t
    apply Measurable.stronglyMeasurable
    change Measurable[readSigma P (fun x=>(R x).absolute (s+t))] (U t)
    apply measurable_readSigma_of_ae P _ (hmU t)
    let H (x : Ω) := (R x).absolute (s+t)
    have hH := aemeasurable_absolute hR hGood (aemeasurable_const (b:=s+t))
    let A := hH.mk H
    have hA : Measurable[readSigma P H] A := by
      rw [N21_1Pair.disk_readSigma_congr hH.ae_eq_mk]
      exact N21_3.measurable_readSigma P measurable_id hH.measurable_mk (fun _=>rfl)
    have hg := (measurable_planeEval measurable_planeContinuous planeContinuous_cont (measurable_const (a:=s+t))).1
    refine (hg.comp hA).stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [hH.ae_eq_mk,hRe t] with x hx hy
    change H x=A x at hx
    change (planeContinuous (A x)).U (s+t)=U t x
    rw [←hx]
    exact hy.1
  · intro t
    apply Measurable.stronglyMeasurable
    change Measurable[readSigma P (fun x=>(R x).absolute (s+t))] (X t)
    apply measurable_readSigma_of_ae P _ (hmX t)
    let H (x : Ω) := (R x).absolute (s+t)
    have hH := aemeasurable_absolute hR hGood (aemeasurable_const (b:=s+t))
    let A := hH.mk H
    have hA : Measurable[readSigma P H] A := by
      rw [N21_1Pair.disk_readSigma_congr hH.ae_eq_mk]
      exact N21_3.measurable_readSigma P measurable_id hH.measurable_mk (fun _=>rfl)
    have hg := (measurable_planeEval measurable_planeContinuous planeContinuous_cont (measurable_const (a:=s+t))).2.1
    refine (hg.comp hA).stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [hH.ae_eq_mk,hRe t] with x hx hy
    change H x=A x at hx
    change (planeContinuous (A x)).X (s+t)=X t x
    rw [←hx]
    exact hy.2
  · intro x
    exact (hec x).1.1.comp (continuous_const.add NNReal.continuous_coe)
  · intro x
    exact (hec x).2.comp (continuous_const.add NNReal.continuous_coe)
  · filter_upwards [hGood] with x hx t
    simp [U,X,planeContinuous,hx]

end IGBlueprint.Lib.N22_1
