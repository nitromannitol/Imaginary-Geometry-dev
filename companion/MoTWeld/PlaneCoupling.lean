import MoTWeld.Defs
import MoT.S04L4J
import MoT.S04L4F
import MoT.S03F1

/-!
# The pinned plane field of 76.2 and the field of the cone on one space

`planeUnitPinned` fixes the law of the field modulo constants. The free field pinned on the unit circle (two-sided Brownian motion plus the lateral
field) with the insertion `-α log|z|`, and the cone field (first-hit chart, the same lateral field), differ by a radial function which is continuous
off `0` (`ae_diff`). So no change of scale is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PlaneShores

open MoT.Anc MoT.S04L4 MoT.S03F1 MoT.S03F3

/-- The field less its value at the unit test. -/
def cen (h : PlaneField) : PlaneField := shift h (-(h (unitTest ⊤)))

theorem cen_apply (h : PlaneField) (φ : PlaneTest) : cen h φ = h (φ - mass φ • unitTest ⊤) := by
  unfold cen
  rw [shift_eval, map_sub, map_smul, smul_eq_mul]
  show h φ + -h (unitTest ⊤) * mass φ = _
  ring

theorem measurable_cen : Measurable cen := Lib.N2_3R.measurable_fld_iff.2 fun φ => by
  simp only [cen_apply]; exact Lib.N25_2.measurable_eval _

theorem cen_back (h : PlaneField) : cen h + regular ⊤ (fun _ => h (unitTest ⊤)) = h := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  show shift (cen h) _ φ = _
  rw [shift_eval]; unfold cen; rw [shift_eval]; ring

theorem mass_cen (φ : PlaneTest) : ∫ z, (φ - mass φ • unitTest ⊤ : PlaneTest) z = 0 := by
  have h1 : Integrable fun z => φ z := int_mass φ
  have h2 : Integrable fun z => (unitTest ⊤ : PlaneTest) z := int_mass _
  have h3 : ∫ z, (unitTest ⊤ : PlaneTest) z = 1 := Lib.N21_2.mass_unitTest
  show ∫ z, (φ z - mass φ * (unitTest ⊤ : PlaneTest) z) = 0
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul, h3]
  show mass φ - _ = 0
  ring

/-- The insertion. -/
def ins₇₆ (γ W : ℝ) (z : ℂ) : ℝ := -(quantumQ γ - W / (2 * γ)) * Real.log ‖z‖

theorem ins_loc (γ W : ℝ) : LocallyIntegrable (ins₇₆ γ W) := loc_log.smul (-(quantumQ γ - W / (2 * γ)))

/-- **The law modulo constants.** -/
theorem cen_law {γ W : ℝ} {P : Measure PlaneField} (hP : planeUnitPinned γ W P) {Ω : Type} [MeasurableSpace Ω] {R : Measure Ω}
    [IsProbabilityMeasure R] {H : Ω → PlaneField} (hH : HasLawOn R H (gaussField ⊤ (pinKer kerC circ))) :
    AEMeasurable (fun ω => cen (H ω + regular ⊤ (ins₇₆ γ W))) R ∧ R.map (fun ω => cen (H ω + regular ⊤ (ins₇₆ γ W))) = P.map cen := by
  have := hP.1
  have m1 : AEMeasurable (fun ω => cen (H ω + regular ⊤ (ins₇₆ γ W))) R :=
    (measurable_cen.comp (Lib.N25_2.measurable_add_fld _)).comp_aemeasurable hH.1
  refine ⟨m1, ?_⟩
  have hg : IsGauss ⊤ (pinKer kerC circ) R H := (isGauss_iff_law hH.1).2 (by rw [hH.2]; exact isGaussField_pin .plane circ_pin.1)
  have hf : IsFree ⊤ kerC R H := IsGauss.free (Flat.model .plane).ker (good_of_pin .plane circ_pin.1) hg
  refine fld_law_ext fun φ => ?_
  have mc : ∀ φ : PlaneTest, Measurable fun g : PlaneField => cis (g φ) := fun φ => continuous_cis.measurable.comp (Lib.N25_2.measurable_eval φ)
  rw [integral_map m1 (mc φ).aestronglyMeasurable, integral_map measurable_cen.aemeasurable (mc φ).aestronglyMeasurable]
  simp only [cen_apply]
  set ψ : PlaneTest := φ - mass φ • unitTest ⊤ with hψ
  have h0 : mass ψ = 0 := mass_cen φ
  rw [hP.2 ψ h0]
  have e1 : ∀ ω, cis ((H ω + regular ⊤ (ins₇₆ γ W)) ψ) = cis (∫ z, ins₇₆ γ W z * ψ z) * cis (H ω ψ) := fun ω => by
    show cis (H ω ψ + regular ⊤ (ins₇₆ γ W) ψ) = _
    rw [Lib.N25_2.regular_apply ((ins_loc γ W).locallyIntegrableOn _)]
    unfold cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e1]
  rw [integral_const_mul, hf.char ψ h0]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  have e2 : pair kerC ψ ψ = planeCov ψ ψ := rfl
  rw [e2]
  show ((∫ z, ins₇₆ γ W z * ψ z : ℝ) : ℂ) * Complex.I + (Complex.I * ((0 : ℝ) : ℂ) - _) = Complex.I * ((∫ z, ins₇₆ γ W z * ψ z : ℝ) : ℂ) - _
  push_cast; ring

/-! ## The two fields on one space -/

abbrev Smp : Type := TwoSided × PlaneField

/-- The pinned free field. -/
def free₁ (p : Smp) : PlaneField := p.2 + radFld ⊤ (bmL 1 p.1)

/-- The field of the cone. -/
def cone₁ (γ W : ℝ) (p : Smp) : PlaneField := radField γ (firstHit 1 (coneDrift γ W) p.1) p.2

theorem free_law : HasLawOn (fieldSample ⊤ latC) free₁ (gaussField ⊤ (pinKer kerC circ)) := by
  have hprob := (gpath_rad (zero_le_one (α := ℝ))).prob
  have hP := pinned_law .cylinder (.inl ⟨rfl, rfl, rfl⟩)
  have hM : MeasurePreserving (fun p : Smp => (bmL 1 p.1, p.2)) (fieldSample ⊤ latC) ((radLaw 1).prod (gaussField ⊤ latC)) :=
    (mp_bmL 1).prod (MeasurePreserving.id _)
  refine ⟨hP.1.comp_quasiMeasurePreserving hM.quasiMeasurePreserving, ?_⟩
  have hP1 := hP.1
  rw [← hP.2]
  rw [← hM.map_eq] at hP1 ⊢
  exact (AEMeasurable.map_map_of_aemeasurable hP1 hM.measurable.aemeasurable).symm

theorem cone_law (γ W : ℝ) : HasLawOn (fieldSample ⊤ latC) (cone₁ γ W) (coneField γ W) :=
  ⟨(firstHit_law γ Lat.cylinder _).1, rfl⟩

/-- **The two fields differ by a function which is continuous off `0`**, also with a constant added. -/
theorem ae_diff (γ W : ℝ) : ∀ᵐ p ∂fieldSample ⊤ latC, ∀ K : ℝ, ∃ u : ℂ → ℝ, ContinuousOn u {0}ᶜ ∧ LocallyIntegrable u volume ∧
    cen (free₁ p + regular ⊤ (ins₇₆ γ W)) + regular ⊤ (fun _ => K) = cone₁ γ W p + regular ⊤ u := by
  have hB : ∀ᵐ b ∂twoSided, Tme (bmL 1 b) := by
    obtain ⟨r, -, h⟩ := exists_rad (zero_le_one (α := ℝ)) ⊤
    rw [← (mp_bmL 1).map_eq] at h
    exact (ae_of_ae_map (mp_bmL 1).measurable.aemeasurable h).mono fun b hb => tme_iff.2 hb.1
  filter_upwards [ae_sample (S04B1.ae_zero 1 (coneDrift γ W)), ae_sample (ae_tme_hp (zero_le_one (α := ℝ)) (coneDrift γ W)), ae_sample hB] with p h0 h1 h2 K
  set f := two (hp 1 (coneDrift γ W) p.1) with hf
  set K' : ℝ := K - (free₁ p + regular ⊤ (ins₇₆ γ W)) (unitTest ⊤)
  have hlog : LocallyIntegrable fun z : ℂ => f (Real.log ‖z‖) - Q γ * Real.log ‖z‖ := h1.sub (loc_log.smul (Q γ))
  have hi : LocallyIntegrable fun z : ℂ => bmL 1 p.1 (Real.log ‖z‖) + ins₇₆ γ W z + K' - (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) :=
    ((h2.add (ins_loc γ W)).add (locallyIntegrable_const K')).sub hlog
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) {0}ᶜ := fun z hz =>
    ((Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp continuous_norm.continuousAt).continuousWithinAt
  refine ⟨_, ?_, hi, ?_⟩
  · have c1 : ContinuousOn (fun z : ℂ => bmL 1 p.1 (Real.log ‖z‖)) {0}ᶜ := (bmL 1 p.1).continuous.comp_continuousOn hl
    have c2 : ContinuousOn (fun z : ℂ => f (Real.log ‖z‖)) {0}ᶜ := f.continuous.comp_continuousOn hl
    exact ((c1.add (continuousOn_const.mul hl)).add continuousOn_const).sub (c2.sub (continuousOn_const.mul hl))
  · refine Lib.N25_2.fld_ext fun φ => ?_
    have e0 : cone₁ γ W p = radField γ f p.2 := by unfold cone₁; rw [firstHit_eq h0]
    rw [e0]
    show shift (cen _) K φ = radField γ f p.2 φ + regular ⊤ _ φ
    unfold cen
    rw [shift_eval, shift_eval, radField_apply γ h1, Lib.N25_2.regular_apply (hi.locallyIntegrableOn _)]
    show p.2 φ + regular ⊤ (fun z => bmL 1 p.1 (Real.log ‖z‖)) φ + regular ⊤ (ins₇₆ γ W) φ + _ + _ = _
    rw [Lib.N25_2.regular_apply (LocallyIntegrable.locallyIntegrableOn h2 _), Lib.N25_2.regular_apply ((ins_loc γ W).locallyIntegrableOn _)]
    have i1 := int_test h2 φ
    have i2 := int_test (ins_loc γ W) φ
    have i3 := int_mass φ
    have i4 := int_test h1 φ
    have i5 := int_test loc_log φ
    have e : ∫ z, (bmL 1 p.1 (Real.log ‖z‖) + ins₇₆ γ W z + K' - (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖)) * φ z =
        (∫ z, bmL 1 p.1 (Real.log ‖z‖) * φ z) + (∫ z, ins₇₆ γ W z * φ z) + K' * (∫ z, φ z) -
          ((∫ z, f (Real.log ‖z‖) * φ z) - Q γ * ∫ z, Real.log ‖z‖ * φ z) := by
      have j1 : Integrable fun z => bmL 1 p.1 (Real.log ‖z‖) * φ z + ins₇₆ γ W z * φ z := i1.add i2
      have j2 : Integrable fun z => bmL 1 p.1 (Real.log ‖z‖) * φ z + ins₇₆ γ W z * φ z + K' * φ z := j1.add (i3.const_mul _)
      have j3 : Integrable fun z => f (Real.log ‖z‖) * φ z - Q γ * (Real.log ‖z‖ * φ z) := i4.sub (i5.const_mul _)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i4 (i5.const_mul _), ← integral_add i1 i2,
        ← integral_add j1 (i3.const_mul _), ← integral_sub j2 j3]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      ring
    rw [e]
    ring

end MoT.Weld.PlaneShores
