import IGBlueprint.Lib.N21_3LiftBrownian
import IGBlueprint.Lib.N21_3Mod

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem exists_record_inner_event {p : Seed} {J : Measure (PlanePair p)} {t : ℝ}
    {E : Set (PlanePair p)} (hE : MeasurableSet[recFilt J p.ρ t] E)
    {P : PlanePair p→Prop} (h : ∀ᵐ x∂J,x∈E↔P x) :
    ∃ S : Set (PlanePair p),MeasurableSet[recFilt J p.ρ t] S ∧ S⊆E ∧
      (∀ x∈S,P x) ∧ (∀ᵐ x∂J,x∈S↔P x) := by
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let S := E\N
  refine ⟨S,hE.diff (recFilt_null hNm hN0),diff_subset,fun x hx=>?_,?_⟩
  · have hh : x∈E↔P x := by
      by_contra h'
      exact hx.2 (hN h')
    exact hh.1 hx.1
  · filter_upwards [h,measure_eq_zero_iff_ae_notMem.1 hN0] with x hx hy
    simpa [S,hy] using hx

theorem mode_re_version_adapted {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {δ T : ℝ} (hδ0 : 0≤δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst*Real.exp (-T))
    {a : ℂ→ℝ} (hac : Continuous a) (hsupp : ∀ x,δ<‖x‖→a x=0)
    (hrad : ∀ (c : Circle) (y : ℂ),a (c*y)=a y)
    (b : LQGMetric.TestOn puncPlane) (hb : ∀ z,b z=a z*z.re)
    {u : ℝ} (hu : u≤T) {Y : PlanePair p→ℝ} (hYm : Measurable Y) (hYe : Y=ᵐ[J] modeRe p a u) :
    Measurable[recFilt J p.ρ u] Y := by
  have hm (q : ℝ) : AEStronglyMeasurable[recFilt J p.ρ u]
      (fun x=>charGaussian (q*modeRe p a u x) (q^2*modeVar p (planeTest b) u x)) J := by
    refine (stronglyMeasurable_condExp (m:=recFilt J p.ρ u) (μ:=J) (f:=fun x : PlanePair p=>x.2.character (q • planeTest b))).aestronglyMeasurable.congr ?_
    filter_upwards [condExp_char_mode_re hJ hδ0 hδ hac hsupp hrad b hb q hu,
      greenCov_mode_smul hJ hδ hsupp b hb q hu] with x h hv
    rw [h,hv]
    rfl
  have h := (aestronglyMeasurable_sub_of_charGaussian hm).1
  exact measurable_readSigma_of_ae J _ hYm (h.congr hYe.symm)

theorem mode_im_version_adapted {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {δ T : ℝ} (hδ0 : 0≤δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst*Real.exp (-T))
    {a : ℂ→ℝ} (hac : Continuous a) (hsupp : ∀ x,δ<‖x‖→a x=0)
    (hrad : ∀ (c : Circle) (y : ℂ),a (c*y)=a y)
    (b : LQGMetric.TestOn puncPlane) (hb : ∀ z,b z=a z*z.im)
    {u : ℝ} (hu : u≤T) {Y : PlanePair p→ℝ} (hYm : Measurable Y) (hYe : Y=ᵐ[J] modeIm p a u) :
    Measurable[recFilt J p.ρ u] Y := by
  have hm (q : ℝ) : AEStronglyMeasurable[recFilt J p.ρ u]
      (fun x=>charGaussian (q*modeIm p a u x) (q^2*modeVar p (planeTest b) u x)) J := by
    refine (stronglyMeasurable_condExp (m:=recFilt J p.ρ u) (μ:=J) (f:=fun x : PlanePair p=>x.2.character (q • planeTest b))).aestronglyMeasurable.congr ?_
    filter_upwards [condExp_char_mode_im hJ hδ0 hδ hac hsupp hrad b hb q hu,
      greenCov_mode_smul hJ hδ hsupp b hb q hu] with x h hv
    rw [h,hv]
    rfl
  have h := (aestronglyMeasurable_sub_of_charGaussian hm).1
  exact measurable_readSigma_of_ae J _ hYm (h.congr hYe.symm)

end IGBlueprint.Lib.N21_3
