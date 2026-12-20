import IGBlueprint.Lib.N10_1Width
import IGBlueprint.Lib.N9_2Run

/-! The starting factor depends on x but cancels in the tail probability.
No measurability of the uncountable pathwise exceedance is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1


open QuantumZipper.CA.Koebe

def tailFactor (B α b a : ℝ) : ℝ :=
  4 * (widthScale B α / (4 * koebeCovConst)) ^ a * upperFactor B α b

theorem tailFactor_pos {B α b a : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hb : 0 ≤ b) :
    0 < tailFactor B α b a := by
  have h := koebeCovConst_pos
  unfold tailFactor upperFactor widthScale
  positivity

theorem scale_cancel {B α b a x u : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hx : 0 < x) (hu : 0 < u) :
    ((widthScale B α / x) ^ a * upperFactor B α b) /
      ((koebeCovConst / (1 / (4 * u) * x)) ^ a / 4) = tailFactor B α b a * u ^ (-a) := by
  have hc := koebeCovConst_pos
  have hw : 0 < widthScale B α := lt_of_lt_of_le (by norm_num) (widthScale_ge hB hα)
  have h : (widthScale B α / x) / (koebeCovConst / (1 / (4 * u) * x)) =
      (widthScale B α / (4 * koebeCovConst)) / u := by
    field_simp
  rw [show ∀ y z t : ℝ, y * z / (t / 4) = 4 * (y / t) * z by intros; ring,
    ← Real.div_rpow (by positivity) (by positivity),h,
    Real.div_rpow (by positivity) hu.le,tailFactor,Real.rpow_neg hu.le]
  ring

theorem tail_of_stopped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {B α b a x u : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hx : 0 < x) (hu : 0 < u) {E : Set Ω} (F : ℕ → Ω → ℝ)
    (hpos : ∀ n ω, 0 ≤ F n ω) (hint : ∀ n, Integrable (F n) P)
    (hbound : ∀ n, ∫ ω, F n ω ∂P ≤ (widthScale B α / x) ^ a * upperFactor B α b)
    (hhit : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop,
      (koebeCovConst / (1 / (4 * u) * x)) ^ a / 4 ≤ F n ω) :
    P E ≤ ENNReal.ofReal (tailFactor B α b a * u ^ (-a)) := by
  let m := (koebeCovConst / (1 / (4 * u) * x)) ^ a / 4
  have hc := koebeCovConst_pos
  have hm : 0 < m := by unfold m; positivity
  let A (N : ℕ) := {ω | ∀ n ≥ N, m ≤ F n ω}
  have hmon : Monotone A := fun _ _ hij _ h n hn => h n (hij.trans hn)
  have hsub : P E ≤ P (⋃ n, A n) := by
    refine measure_mono_ae ?_
    filter_upwards [hhit] with ω hω hE
    exact mem_iUnion.mpr (eventually_atTop.mp (hω hE))
  refine hsub.trans ?_
  rw [hmon.measure_iUnion]
  refine iSup_le fun n => ?_
  have h := N9_2Run.real_le_of_integral_le (hpos n) (hint n) hm
    (E := A n) (fun _ h => h n le_rfl) (hbound n)
  rw [← scale_cancel hB hα hx hu]
  exact (ENNReal.ofReal_toReal (measure_ne_top P (A n))).symm.trans_le
    (ENNReal.ofReal_le_ofReal h)

end IGBlueprint.Lib.N10_1
