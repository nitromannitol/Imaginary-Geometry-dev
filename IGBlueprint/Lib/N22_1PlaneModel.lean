import IGBlueprint.Lib.N21_2Unique
import LQGMetric.Field.GFFInvariance

/-! The plane field modulo its period, represented by an independent uniform phase. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real
namespace IGBlueprint.Lib.N25_2
open IGBlueprint LQGMetric

/-- The model of the plane field modulo `r`: a whole-plane field plus `r` times a uniform. -/
def model {Ω : Type} (r : ℝ) (h : Ω → Fld ⊤) (x : Ω × ℝ) : Fld ⊤ :=
  LQGMetric.addConst (h x.1) (r * x.2)

theorem isProb_unif : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

theorem measurable_model {Ω : Type} [MeasurableSpace Ω] (r : ℝ) {h : Ω → Fld ⊤}
    (hh : Measurable h) : Measurable (model r h) :=
  GFFInv.measurable_distC_iff.2 fun φ => by
    simp only [model, GFFInv.addConst_apply]
    exact ((GFFInv.measurable_pair φ).comp (hh.comp measurable_fst)).add
      (measurable_const.mul (measurable_const.mul measurable_snd))

theorem isWPField_model {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld ⊤} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) :
    IsWPField ((P.prod (volume.restrict (Icc (0 : ℝ) 1))).map (reduceField r ∘ model r h)) := by
  haveI := isProb_unif
  have hR : Measurable (reduceField r ∘ model r h) :=
    (N21_2.measurable_reduce r).comp (measurable_model r hh.measurable)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance, ?_⟩
  intro φ hφ
  rw [integral_map hR.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  simp only [Function.comp_apply, N21_2.character_reduce hr hφ, model, GFFInv.addConst_apply,
    N21_2.cis_add]
  rw [integral_prod_mul (f := fun ω => cis (h ω φ)) (g := fun u => cis ((∫ x, φ x) * (r * u)))]
  obtain ⟨n, hn⟩ := hφ
  split_ifs with hm
  · rw [N21_2.gff_char hh φ hm]
    have hm' : (∫ x, φ x) = 0 := hm
    simp [hm', cis]
  · have hn0 : n ≠ 0 := by
      rintro rfl
      apply hm
      have : r * mass φ = 0 := by rw [hn]; simp
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hr.ne'
      · exact h0
    have e : (fun u : ℝ => cis ((∫ x, φ x) * (r * u))) =
        fun u : ℝ => Complex.exp ((2 * π * n * Complex.I) * u) := by
      funext u
      unfold cis
      congr 1
      have : (∫ x, φ x) * (r * u) = (r * mass φ) * u := by unfold mass; ring
      rw [this, hn]
      push_cast
      ring
    rw [e]
    rw [N21_2.phase_integral n hn0, mul_zero]

theorem wpField_eq_model {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld ⊤} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) :
    wpField r = (P.prod (volume.restrict (Icc (0 : ℝ) 1))).map (reduceField r ∘ model r h) :=
  N21_2.isWPField_unique hr (Classical.epsilon_spec ⟨_, isWPField_model hh hr⟩)
    (isWPField_model hh hr)

end IGBlueprint.Lib.N25_2
