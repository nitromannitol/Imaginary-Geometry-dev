import IGBlueprint.Lib.N30_2PatchReplay
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S03A4
import MoT.S03A5
import MoT.Anc7Def
import MoT.S03S2H
import MoT.S05M6E
import MoT.SrfOpen

/-!
# Piece 9b2a, part D: the area of the field in the strip chart

`locGFF_free`: a free field on the plane modulo constants, plus a logarithm at `0`, lies off `0` in the class of Section 3, for any additive constant.
`good_plane`: so its area off `0` obeys the rules of 3.1 on one event, for all charts at once.
`readings`, `good_shift`: these rules pass to every chart and to every added constant, for one field, without probability.
The vertical sections are in part E.

Used from others: 3.S2 (`S03S2`), 3.A2 (`S03A2.area_class`, `S03A2M`), 3.A4 (`S03A4.area_chart`), 3.A5 (`S03A5.diffuse_support`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

open Anc Anc6 Anc7 S03S2

/-! ## The class -/

theorem points_deleted : points deletedPlane = {0}ᶜ := isOpen_compl_singleton.interior_eq

theorem cont_planeMean (γ w : ℝ) : ContinuousOn (planeMean γ w) (points deletedPlane) := by
  rw [points_deleted]
  exact continuousOn_const.mul (Real.continuousOn_log.comp continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 hz)

theorem locInt_planeMean (γ w : ℝ) (U : Window) : LocallyIntegrableOn (planeMean γ w) (points U) :=
  (((QuantumZipper.K3.locallyIntegrable_log_norm.smul (-(Q γ - w / (2 * γ)))).locallyIntegrableOn _).congr
    (Eventually.of_forall fun z => by simp [planeMean]))

/-- The field off the mark: `G - α₀ log|z|` with `G` free on the plane modulo constants. -/
theorem locGFF_free {γ w : ℝ} {ν : Measure PlaneField}
    (hν : S03F1.IsFree ⊤ S03F1.kerC ν fun y => y - regular ⊤ (planeMean γ w)) :
    LocGFF deletedPlane (ν.map (restrictField deletedPlane)) := by
  have hP := hν.prob
  have h1 : LocGFF ⊤ (ν.map fun y => y - regular ⊤ (planeMean γ w)) :=
    locGFF_of fun z _ => ⟨1, one_pos, subset_univ _, dom_free .plane hν le_top⟩
  have h2 := loc_rest (V := deletedPlane) le_top h1
  have hr := Lib.N2_3R.measurable_restrictField (V := deletedPlane) (U := ⊤) le_top
  rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hν.meas] at h2
  have h3 := locGFF_add (u := fun _ => planeMean γ w) (hr.comp_aemeasurable hν.meas) (fun _ => measurable_const)
    (Eventually.of_forall fun _ => cont_planeMean γ w) h2
  convert h3 using 2
  funext y
  have e : y = (y - regular ⊤ (planeMean γ w)) + regular ⊤ (planeMean γ w) := (sub_add_cancel _ _).symm
  conv_lhs => rw [e, rest_add le_top, rest_reg le_top (locInt_planeMean γ w ⊤)]
  rfl

/-- The field of the common experiment is such a field. -/
theorem isFree_of_pair {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField}
    (E : InwardPair γ w P a h) :
    S03F1.IsFree ⊤ S03F1.kerC (P.map h) fun y => y - regular ⊤ (planeMean γ w) := by
  have hP := E.field.prob
  have hm : AEMeasurable h P := by have := E.field.meas; rwa [Measure.restrict_univ] at this
  have hs : Measurable fun y : PlaneField => y - regular ⊤ (planeMean γ w) := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    exact (S03F1.measurable_eval φ).sub_const (regular ⊤ (planeMean γ w) φ)
  have hcis : Continuous cis := by unfold cis; fun_prop
  refine ⟨⟨by rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩, hs.aemeasurable, fun φ hφ => ?_⟩
  rw [integral_map hm (f := fun y : PlaneField => cis ((y - regular ⊤ (planeMean γ w)) φ))
    ((hcis.measurable.comp ((S03F1.measurable_eval φ).comp hs)).aestronglyMeasurable)]
  have h1 := E.field.char φ hφ
  have h2 : ∫ ω, cis (h ω φ) ∂P = charGaussian (∫ z, planeMean γ w z * φ z) (S03F1.pair S03F1.kerC φ φ) := by
    have h3 := integral_condExp (μ := P) (f := fun ω => cis (h ω φ)) E.field.le
    rw [← h3]
    simp only [indicator_univ] at h1
    rw [integral_congr_ae (h1.mono fun ω hω => hω (mem_univ ω))]
    simp
  have e : ∀ ω, cis ((h ω - regular ⊤ (planeMean γ w)) φ) = cis (-∫ z, planeMean γ w z * φ z) * cis (h ω φ) := fun ω => by
    have h1 : (h ω - regular ⊤ (planeMean γ w)) φ = h ω φ - regular ⊤ (planeMean γ w) φ := rfl
    rw [h1, reg_apply (locInt_planeMean γ w ⊤), ← S05M6.cis_add]; congr 1; ring
  simp only [e]
  rw [integral_const_mul, h2, S05M6.cis_mul_charGaussian]
  congr 1; ring

/-! ## The rules of the area in the plane -/

/-- The good event for the area with no atoms and full support. -/
theorem good_plane {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) {ν : Measure PlaneField}
    (hν : S03F1.IsFree ⊤ S03F1.kerC ν fun y => y - regular ⊤ (planeMean γ w)) :
    ∀ᵐ y ∂ν, Sk03.AreaGood γ (restrictField deletedPlane y) ∧
      diffuseSupport (points deletedPlane) (qArea γ (restrictField deletedPlane y)) := by
  have hr := Lib.N2_3R.measurable_restrictField (V := deletedPlane) (U := ⊤) le_top
  have h := locGFF_free hν
  refine ae_of_ae_map hr.aemeasurable (p := fun k => Sk03.AreaGood γ k ∧ diffuseSupport (points deletedPlane) (qArea γ k)) ?_
  filter_upwards [S03A2.area_class hγ _ _ h, S03A2M.class_test.1 _ _ h, (S03A5.diffuse_support hγ).1 _ _ h] with k h1 h2 h3
  exact ⟨⟨h1.self.lim, h1.self.bands, h2⟩, h3⟩

theorem conf_open {ψ : ℂ → ℂ} {V U : Window} (hψ : Conf ψ V U) {B : Set ℂ} (hB : B ⊆ points V) (ho : IsOpen B) : IsOpen (ψ '' B) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hd : HasStrictDerivAt ψ (deriv ψ z) z :=
    ((hψ.diff.analyticAt (V.isOpen.mem_nhds (hB hz))).hasStrictFDerivAt).hasStrictDerivAt
  rw [← hd.map_nhds_eq (hψ.deriv_ne (hB hz))]
  exact image_mem_map (ho.mem_nhds hz)

theorem conf_comp {f g : ℂ → ℂ} {U V W : Window} (hf : Conf f V U) (hg : Conf g W V) : Conf (f ∘ g) W U :=
  ⟨hf.diff.comp hg.diff hg.maps, hf.inj.comp hg.inj hg.maps, hf.maps.comp hg.maps⟩

/-- **The readings in a chart**, from one good field and any chart, with any constant added. No probability. -/
theorem readings {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {k : Fld U} (H : Sk03.AreaGood γ k)
    (hs : diffuseSupport (points U) (qArea γ k)) {ψ : ℂ → ℂ} (hψ : Conf ψ V U) : AreaReadings γ (chg γ V ψ k) := by
  obtain ⟨H1, h1⟩ := S03A4.area_chart hγ H hψ
  refine ⟨H1.lim, ⟨fun x => ?_, fun B hB ho hne => ?_⟩, fun u hu => (S03A2M.area_add hγ H1 hu).2, fun W φ hφ B hB hBm => ?_⟩
  · by_cases hx : x ∈ points V
    · rw [h1 {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact hs.1 _
    · exact measure_mono_null (singleton_subset_iff.2 hx) H1.lim.1
  · rw [h1 B hB ho.measurableSet]
    exact hs.2 _ ((image_mono hB).trans (mapsTo_iff_image_subset.1 hψ.maps)) (conf_open hψ hB ho) (hne.image ψ)
  · exact (S03A4.area_chart hγ H1 hφ).2 B hB hBm

theorem good_shift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {k : Fld U} (H : Sk03.AreaGood γ k)
    (hs : diffuseSupport (points U) (qArea γ k)) (c : ℝ) :
    Sk03.AreaGood γ (shift k c) ∧ diffuseSupport (points U) (qArea γ (shift k c)) ∧ qArea γ (shift k c) ≪ qArea γ k ∧
      qArea γ k ≪ qArea γ (shift k c) := by
  obtain ⟨h1, h2⟩ := S03A2M.area_add hγ H (u := fun _ => c) continuousOn_const
  have h3 : qArea γ k ≪ (qArea γ k).withDensity fun _ => ENNReal.ofReal (Real.exp (γ * c)) :=
    withDensity_absolutelyContinuous' aemeasurable_const (Eventually.of_forall fun _ => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have h4 : qArea γ (shift k c) ≪ qArea γ k := by
    show qArea γ (k + regular U fun _ => c) ≪ _
    rw [h2]; exact withDensity_absolutelyContinuous _ _
  have h5 : qArea γ k ≪ qArea γ (shift k c) := by
    show _ ≪ qArea γ (k + regular U fun _ => c)
    rw [h2]; exact h3
  exact ⟨h1, ⟨fun x => h4 (hs.1 x), fun B hB ho hne => pos_iff_ne_zero.2 fun h0 => (hs.2 B hB ho hne).ne' (h5 h0)⟩, h4, h5⟩

end MoT.S09B2A
