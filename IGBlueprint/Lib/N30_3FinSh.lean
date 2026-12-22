import IGBlueprint.Lib.N30_3FinTurn
import IGBlueprint.Lib.N22_1KernShift
import IGBlueprint.Lib.N25_1FinAsm

/-!
# Node 30.3, one ray under a translation: the field

`field_shift`: under the density `dens b.m v (-p.r)` the field is distributed as the field translated by
`p.r • v`, in proper windows (`field_proper`) and in the plane (`field_plane`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_3FinSh

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_3Fin LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_densE {U : Window} (m : ℂ → ℝ) (v : zsSub (U : Set ℂ)) (t : ℝ) :
    Measurable fun g : Fld U => ENNReal.ofReal (N26_1Fin.dens m v t g) :=
  (N26_1Fin.measurable_dens v t).ennreal_ofReal

theorem lint_dens {X : Type} [MeasurableSpace X] {μ : Measure X} {d f : X → ℝ≥0∞} (hd : Measurable d)
    (hf : Measurable f) : ∫⁻ x, f x ∂μ.withDensity d = ∫⁻ x, d x * f x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul _ hd hf

/-- **Proper windows.** -/
theorem field_proper {U : Window} {m : ℂ → ℝ} (hU : ZBAdmissible U) (hm : Harmonic (points U) m) {h : Ω → Fld U}
    (hh : Measurable h) (hl : P.map h = gffLaw U m) (v : zsSub (U : Set ℂ)) (r : ℝ) {G : Fld U → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, G (h x) ∂P = ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens m v (-r) (h x)) * G (h x + r • regular U v.1) ∂P := by
  have hml : LocallyIntegrableOn m (points U) := by
    have hc : ContinuousOn m (points U) := fun z hz => ((hm z hz).1.continuousAt).continuousWithinAt
    exact hc.locallyIntegrableOn U.isOpen.measurableSet
  have hd := measurable_densE m v (-r)
  have h1 := N25_2.gff_gffLaw hU hml
  have h2 := N26_1Fin.gff_tilt hU hml h1 v (-r)
  have hT : Measurable fun g : Fld U => g + r • regular U v.1 := N25_2.measurable_add_fld _
  have hT' : Measurable fun g : Fld U => id g + (- -r) • regular U v.1 := N25_2.measurable_add_fld _
  have hP1 := h1.1
  have hP2 := h2.1
  have h3 : ((gffLaw U m).withDensity fun g => ENNReal.ofReal (N26_1Fin.dens m v (-r) g)).map
      (fun g => g + r • regular U v.1) = gffLaw U m := by
    have : IsProbabilityMeasure (((gffLaw U m).withDensity fun g =>
        ENNReal.ofReal (N26_1Fin.dens m v (-r) (id g))).map fun g => id g + (- -r) • regular U v.1) :=
      (Measure.isProbabilityMeasure_map_iff hT'.aemeasurable).2 hP2
    have h4 : ((gffLaw U m).withDensity fun g => ENNReal.ofReal (N26_1Fin.dens m v (-r) (id g))).map
        (fun g => id g + (- -r) • regular U v.1) = gffLaw U m := by
      refine N21_2Fin.finite_law_fld fun φ => ?_
      rw [integral_map hT'.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable,
        N26_1Fin.gff_char hU h2 φ]
      exact (N26_1Fin.gff_char hU h1 φ).symm
    rw [neg_neg] at h4
    exact h4
  have e1 : ∫⁻ x, G (h x) ∂P = ∫⁻ g, G g ∂gffLaw U m := by rw [← hl, lintegral_map hG hh]
  have e2 : ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens m v (-r) (h x)) * G (h x + r • regular U v.1) ∂P =
      ∫⁻ g, ENNReal.ofReal (N26_1Fin.dens m v (-r) g) * G (g + r • regular U v.1) ∂gffLaw U m := by
    rw [← hl]; exact (lintegral_map (hd.mul (hG.comp hT)) hh).symm
  rw [e1, e2]
  refine Eq.trans ?_ (lint_dens hd (hG.comp hT))
  conv_lhs => rw [← h3]
  exact lintegral_map hG hT

theorem plane_law {r : ℝ} (hr : 0 < r) : (Background.plane r).law = (wpField r).map ModField.rep := by
  have hne : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have e : (Background.plane r).law = (wpField r).map fun g => (Gauge.turns r).localize ⊤ g.rep := by
    unfold Background.law; exact ite_eq_left rfl
  rw [e]
  congr 1
  funext g
  show (reduceField r (restrictField ⊤ g.rep)).rep = g.rep
  rw [N28_2Fin.restrict_self, (N25_2Pin.rep_spec hne hr _).1]

/-- **The plane.** -/
theorem field_plane {r : ℝ} (hr : 0 < r) {h : Ω → PlaneField} (hh : Measurable h)
    (hl : P.map h = (Background.plane r).law) (v : zsSub ((⊤ : Opens ℂ) : Set ℂ)) {G : PlaneField → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, G (h x) ∂P = ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens (fun _ => 0) v (-r) (h x)) *
      G ((Gauge.turns r).pin (h x + r • regular ⊤ v.1)) ∂P := by
  have hne : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hrep : Measurable (ModField.rep : ModField ⊤ r → PlaneField) := N21_2Fin.measurable_rep hr
  have hd := measurable_densE (U := ⊤) (fun _ => 0) v (-r)
  have hT : Measurable fun g : PlaneField => (Gauge.turns r).pin (g + r • regular ⊤ v.1) :=
    (N25_2Pin.measurable_pin_turns hne hr).comp (N25_2.measurable_add_fld _)
  have hs := measurable_slide (V := ⊤) hr (dirFld ⊤ v r)
  have hs' := measurable_slide (V := ⊤) hr (dirFld ⊤ v (-r))
  rw [plane_law hr] at hl
  have e1 : ∫⁻ x, G (h x) ∂P = ∫⁻ g : WPField r, G g.rep ∂wpField r := by
    rw [← lintegral_map hG hh, hl, lintegral_map hG hrep]
  have e2 : ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens (fun _ => 0) v (-r) (h x)) *
      G ((Gauge.turns r).pin (h x + r • regular ⊤ v.1)) ∂P =
      ∫⁻ g : WPField r, ENNReal.ofReal (N26_1Fin.dens (fun _ => 0) v (-r) g.rep) *
        G ((Gauge.turns r).pin (g.rep + r • regular ⊤ v.1)) ∂wpField r := by
    refine (lintegral_map (hd.mul (hG.comp hT)) hh).symm.trans ?_
    rw [hl]; exact lintegral_map (hd.mul (hG.comp hT)) hrep
  have hf : Measurable fun g : WPField r => G (slide (dirFld ⊤ v r) g).rep := hG.comp (hrep.comp hs)
  have e3 : ∫⁻ g : WPField r, G g.rep ∂wpField r =
      ∫⁻ g : WPField r, G (slide (dirFld ⊤ v r) g).rep ∂tiltW v (-r) := by
    rw [← map_slide hr v (-r), lintegral_map hf hs']
    refine lintegral_congr fun g => ?_
    have : dirFld ⊤ v (-r) + dirFld ⊤ v r = 0 := by
      unfold dirFld; rw [neg_smul, neg_add_cancel]
    rw [slide_slide hr, this, slide_zero hr]
  rw [e1, e2, e3]
  have e4 : tiltW (r := r) v (-r) = (wpField r).withDensity fun g =>
      ENNReal.ofReal (N26_1Fin.dens (fun _ => 0) v (-r) g.rep) := by
    unfold tiltW
    congr 1
    funext g
    unfold N26_1Fin.dens
    congr 2
    rw [show energy (points ⊤) v.1 = gradEnergy v.1 from en_eq_grad v.2,
      show cmTestOn v = lapT v from TestFunction.ext fun _ => rfl]
    simp only [zero_mul, integral_zero, mul_zero, neg_zero, zero_sub]
    unfold dirCoord; ring
  rw [e4]
  exact lint_dens (hd.comp hrep) hf

variable {b : Background} {p : Seed}

/-- **The law of the field under the density.** -/
theorem field_shift (hp : p.good) (hf : b.fits p) {h : Ω → Fld b.U} (hh : Measurable h)
    (hl : P.map h = b.law) (v : zsSub (b.U : Set ℂ)) {G : Fld b.U → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (h x) ∂P =
      ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens b.m v (-p.r) (h x)) * G (turnF b p.r v (h x)) ∂P := by
  rcases N25_1Fin.bg_cases hf with ⟨hU, U, m, rfl, h1, h2, -⟩ | ⟨hU, rfl⟩
  · simp only [turnF_proper hU]
    exact field_proper h1.2 h2 hh (hl.trans (by unfold Background.law; exact ite_eq_right hU)) v p.r hG
  · simp only [turnF_top hp hf hU]
    exact field_plane (N21_3Fin.r_pos hp) hh hl v hG

end IGBlueprint.Lib.N30_3FinSh
