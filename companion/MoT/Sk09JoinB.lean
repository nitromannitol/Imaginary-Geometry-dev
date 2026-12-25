import MoT.Sk09Def
import MoT.S03F1
import MoT.S05M6F

/-!
# Section 9, the join, part B: the two experiments in the words of the numbered statements

* `inwardPair_circleRay`: `h¹` (unit circle pin) and an independent ray are the common experiment `Anc7.InwardPair`;
* `map_inwardCurve`: cone and ray, read through the curve, are cone and curve of Theorem 9.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09

open Anc Anc6 Anc7

theorem prob_wpLaw {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : IsProbabilityMeasure (wpLaw (γ ^ 2) (w - 2) 0) :=
  (Lib.N73_1Fin.wp_law (ρ := w - 2) 0 (by have := hγ.1; positivity) (by linarith)).1

instance (θ : ℝ) : IsProbabilityMeasure (modelC θ) := by unfold modelC; infer_instance

theorem locInt_plane (θ : ℝ) : LocallyIntegrableOn (fun z : ℂ => -θ * Real.log ‖z‖) (points (⊤ : Window)) := by
  have h := S05M6.locInt_log 0 (points (⊤ : Window))
  simp only [sub_zero] at h
  intro x hx
  obtain ⟨u, hu, hi⟩ := h x hx
  exact ⟨u, hu, hi.const_mul (-θ)⟩

/-- The characters of `h¹` on tests of mass zero. -/
theorem modelC_char (θ : ℝ) (φ : Test (⊤ : Window)) (h0 : ∫ z, φ z = 0) :
    ∫ h, cis (h φ) ∂modelC θ = charGaussian (∫ z, -θ * Real.log ‖z‖ * φ z) (S03F1.pair S03F1.kerC φ φ) := by
  have hG := (S03F1.isGaussField_pin S03F1.Flat.plane S03F1.circ_pin.1).2 φ
  have hm : Measurable fun G : PlaneField => G + regular ⊤ fun z => -θ * Real.log ‖z‖ := Lib.N25_2.measurable_add_fld _
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hp : S03F1.pair (S03F1.pinKer S03F1.kerC S03F1.circ) φ φ = S03F1.pair S03F1.kerC φ φ := by
    have hi : Integrable fun z => φ z * S03F1.pot S03F1.kerC S03F1.circ z :=
      ((φ.continuous.mul S03F1.circ_pin.1.cont).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
    have := S03F1.pair_pin S03F1.Model.plane.ker φ (∫ u, S03F1.pot S03F1.kerC S03F1.circ u ∂S03F1.circ) hi
    exact Eq.trans rfl (this.trans (by rw [h0]; ring))
  unfold modelC
  rw [integral_map (f := fun h : PlaneField => cis (h φ)) hm.aemeasurable (hcis.measurable.comp (S03F1.measurable_eval φ)).aestronglyMeasurable]
  have e : ∀ G : PlaneField, cis ((G + regular ⊤ fun z => -θ * Real.log ‖z‖) φ) =
      cis (∫ z, -θ * Real.log ‖z‖ * φ z) * cis (G φ) := fun G => by
    have h1 : (G + regular ⊤ fun z => -θ * Real.log ‖z‖) φ = G φ + (regular ⊤ fun z => -θ * Real.log ‖z‖ : PlaneField) φ := rfl
    rw [h1, S03F4.regular_eval (locInt_plane θ), add_comm, S05M6.cis_add]
  simp only [e]
  rw [integral_const_mul, hG, S05M6.cis_mul_charGaussian, add_zero]
  exact congrArg _ hp

/-- **`h¹` and an independent ray are the common experiment.** -/
theorem inwardPair_circleRay {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    InwardPair γ w (circleRay γ w) Prod.snd Prod.fst := by
  have := prob_wpLaw hγ hw
  have hcis : Continuous cis := by unfold cis; fun_prop
  refine ⟨measurable_snd, ?_, ?_⟩
  · unfold circleRay; rw [Measure.map_snd_prod]; simp
  · refine ⟨by unfold circleRay; infer_instance, measurable_snd.comap_le, MeasurableSet.univ, measurable_fst.aemeasurable, fun φ h0 => ?_⟩
    have hP : IsProbabilityMeasure (circleRay γ w) := by unfold circleRay; infer_instance
    have hind : Indep (MeasurableSpace.comap (Prod.fst : PlaneField × PlaneRay → PlaneField) inferInstance)
        (MeasurableSpace.comap (Prod.snd : PlaneField × PlaneRay → PlaneRay) inferInstance) (circleRay γ w) :=
      indepFun_prod (μ := modelC (Q γ - w / (2 * γ))) (ν := wpLaw (γ ^ 2) (w - 2) 0) measurable_id measurable_id
    have hme : Measurable fun h : PlaneField => cis (h φ) := hcis.measurable.comp (S03F1.measurable_eval φ)
    have hsm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : PlaneField × PlaneRay → PlaneField) inferInstance]
        fun p : PlaneField × PlaneRay => cis (p.1 φ) :=
      (hme.comp (comap_measurable _)).stronglyMeasurable
    have hc := condExp_indep_eq (μ := circleRay γ w) measurable_fst.comap_le measurable_snd.comap_le hsm hind
    simp only [indicator_univ]
    filter_upwards [hc] with p hp _
    rw [hp]
    have e : ∫ p, cis (p.1 φ) ∂circleRay γ w = ∫ h, cis (h φ) ∂modelC (Q γ - w / (2 * γ)) := by
      have h1 : (circleRay γ w).map Prod.fst = modelC (Q γ - w / (2 * γ)) := by
        unfold circleRay; rw [Measure.map_fst_prod]; simp
      rw [← h1, integral_map measurable_fst.aemeasurable hme.aestronglyMeasurable]
    rw [e, modelC_char _ φ h0]
    rfl

section Curves

attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable Lib.CurveMeas.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem measurable_rev' : Measurable Curve.rev := Lib.N17_2Rev.continuous_rev.measurable

theorem measurable_inv' : Measurable fun A : Curve => A.map invert :=
  (Lib.N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).measurable

theorem measurable_turn : Measurable fun A : Curve => (A.map invert).rev := measurable_rev'.comp measurable_inv'

end Curves

theorem aemeasurable_inwardCurve {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    AEMeasurable inwardCurve (wpLaw (γ ^ 2) (w - 2) 0) := by
  have hk : 0 < γ ^ 2 ∧ γ ^ 2 < 4 := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  exact measurable_turn.comp_aemeasurable
    (Lib.N73_1Fin.aemeasurable_path ((Lib.N73_1Fin.wp_good (ρ := w - 2) 0 hk (by linarith)).mono fun _ h => h.1))

/-- **Cone and ray, read through the curve, are cone and curve of Theorem 9.1.** -/
theorem map_inwardCurve {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    AEMeasurable (fun p : PlaneField × PlaneRay => (p.1, fun _ : Fin 1 => inwardCurve p.2)) (coneRay γ w) ∧
      (coneRay γ w).map (fun p => (p.1, fun _ : Fin 1 => inwardCurve p.2)) =
        (coneField γ w).prod (oneCurve (zipperOrientedLaw γ w)) := by
  have := prob_wpLaw hγ hw
  have hk : 0 < γ ^ 2 ∧ γ ^ 2 < 4 := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hpath : AEMeasurable PlaneRay.path (wpLaw (γ ^ 2) (w - 2) 0) :=
    Lib.N73_1Fin.aemeasurable_path ((Lib.N73_1Fin.wp_good (ρ := w - 2) 0 hk (by linarith)).mono fun _ h => h.1)
  have hJ := aemeasurable_inwardCurve hγ hw
  have hone : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have hJ1 : AEMeasurable (fun (a : PlaneRay) (_ : Fin 1) => inwardCurve a) (wpLaw (γ ^ 2) (w - 2) 0) := hone.comp_aemeasurable hJ
  have hlaw : (wpLaw (γ ^ 2) (w - 2) 0).map (fun (a : PlaneRay) (_ : Fin 1) => inwardCurve a) = oneCurve (zipperOrientedLaw γ w) := by
    have h1 : zipperOrientedLaw γ w = (wpLaw (γ ^ 2) (w - 2) 0).map inwardCurve := by
      unfold zipperOrientedLaw thinInwardLaw wpTrace
      rw [Measure.map_map measurable_rev' measurable_inv', AEMeasurable.map_map_of_aemeasurable
        (measurable_rev'.comp measurable_inv').aemeasurable hpath]
      rfl
    unfold oneCurve
    rw [h1, AEMeasurable.map_map_of_aemeasurable hone.aemeasurable hJ]
    rfl
  have hq : AEMeasurable (fun p : PlaneField × PlaneRay => (p.1, fun _ : Fin 1 => inwardCurve p.2)) (coneRay γ w) := by
    unfold coneRay
    exact measurable_fst.aemeasurable.prodMk (hJ1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine ⟨hq, ?_⟩
  have e : (fun p : PlaneField × PlaneRay => (p.1, fun _ : Fin 1 => inwardCurve p.2)) =ᵐ[coneRay γ w]
      Prod.map id (hJ1.mk _) := by
    have h2 := Measure.quasiMeasurePreserving_snd (μ := coneField γ w) (ν := wpLaw (γ ^ 2) (w - 2) 0) |>.ae hJ1.ae_eq_mk
    unfold coneRay
    filter_upwards [h2] with p hp
    exact Prod.ext rfl hp
  rw [Measure.map_congr e, coneRay, ← Measure.map_prod_map _ _ measurable_id hJ1.measurable_mk, Measure.map_id,
    ← Measure.map_congr hJ1.ae_eq_mk, hlaw]

end MoT.Sk09
