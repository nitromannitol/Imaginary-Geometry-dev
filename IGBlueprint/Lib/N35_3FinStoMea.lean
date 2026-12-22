import IGBlueprint.Lib.N35_3FinRebFlow
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N27_1DiskCongr

/-!
# Node 35.3: the clock of the other branch is read from the driver up to the present time
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open InteractingSLE.Sec2.Assembly (PCode enc)

namespace Sto

open Reb

/-- The driver stopped at time `t`. -/
def held (W : Angle) (t : ℝ≥0) : Angle := fun s => W (min t s)

/-- The clock of the second branch, read from a code of the driver. -/
def clkR (a : ℂ) (t : ℝ≥0) (c : PCode) : ℝ :=
  (∫ v in (0:ℝ)..t, radialDerivFactor (diskMapRead (c, v.toNNReal, a) * cis (-decodeAngle c v.toNNReal))).re +
    Real.log (1 - ‖a‖^2) - Real.log (1 - ‖diskMapRead (c, t, a)‖^2)

theorem measurable_factor : Measurable radialDerivFactor := by
  unfold radialDerivFactor
  exact (measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)).sub measurable_const

theorem measurable_clkR (a : ℂ) (t : ℝ≥0) : Measurable (clkR a t) := by
  have h1 : Measurable fun x : PCode × ℝ =>
      radialDerivFactor (diskMapRead (x.1, x.2.toNNReal, a) * cis (-decodeAngle x.1 x.2.toNNReal)) := by
    have hv : Measurable fun x : PCode × ℝ => x.2.toNNReal := measurable_real_toNNReal.comp measurable_snd
    refine measurable_factor.comp ((measurable_diskMapRead.comp
      (measurable_fst.prodMk (hv.prodMk measurable_const))).mul (ccont.measurable.comp ?_))
    exact (measurable_decodeAngle_eval.comp (measurable_fst.prodMk hv)).neg
  have h2 : Measurable fun c : PCode => ∫ v in (0:ℝ)..t,
      radialDerivFactor (diskMapRead (c, v.toNNReal, a) * cis (-decodeAngle c v.toNNReal)) := by
    simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ t from t.2)]
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (t:ℝ)))).measurable
  have h3 : Measurable fun c : PCode => diskMapRead (c, t, a) :=
    measurable_diskMapRead.comp (measurable_id.prodMk measurable_const)
  exact ((Complex.measurable_re.comp h2).add_const _).sub
    (Real.measurable_log.comp (measurable_const.sub (h3.norm.pow_const 2)))

/-- The second target is still in the domain, and the clock of its branch has not reached `p`. -/
def early (a : ℂ) (p t : ℝ≥0) : Set (ℝ≥0 → ℝ) :=
  enc ⁻¹' {c | a ∈ radialDomain (decodeAngle c) t ∧ clkR a t c < p}

theorem measurableSet_early (a : ℂ) (p t : ℝ≥0) : MeasurableSet (early a p t) := by
  refine measurable_enc (MeasurableSet.inter ?_ (measurableSet_lt (measurable_clkR a t) measurable_const))
  have h : Measurable fun c : PCode => ((c, t, a) : DiskFlowInput) := measurable_id.prodMk measurable_const
  exact h measurableSet_diskSurvives

theorem held_eq {W : Angle} {t s : ℝ≥0} (h : s ≤ t) : EqOn (held W t) W (Iic s) := fun x hx => by
  show W (min t x) = W x
  rw [min_eq_right ((mem_Iic.1 hx).trans h)]

/-- The event is the event for the whole driver. -/
theorem mem_early {W : Angle} (hW : Continuous W) (a : ℂ) (p t : ℝ≥0) :
    held W t ∈ early a p t ↔ a ∈ radialDomain W t ∧ clk W a t < p := by
  have hc : Continuous (held W t) := hW.comp (continuous_const.min continuous_id)
  have hd : ∀ {s : ℝ≥0}, s ≤ t → radialDomain (held W t) s = radialDomain W s := fun hs =>
    N27_1.DiskCongr.radialDomain_congr (held_eq hs)
  have hm : ∀ {s : ℝ≥0}, s ≤ t → radialMap (held W t) s = radialMap W s := fun hs =>
    N27_1.DiskCongr.radialMap_congr (held_eq hs)
  show (a ∈ radialDomain (decodeAngle (enc (held W t))) t ∧ clkR a t (enc (held W t)) < p) ↔ _
  rw [decodeAngle_enc hc, hd le_rfl]
  refine and_congr_right fun ha => ?_
  have hread : ∀ s ≤ t, diskMapRead (enc (held W t), s, a) = radialMap W s a := fun s hs => by
    unfold diskMapRead
    simp only [decodeAngle_enc hc]
    rw [hd hs, hm hs]
    exact ite_eq_left (dom_le ha hs)
  have hint : (∫ v in (0:ℝ)..t, radialDerivFactor (diskMapRead (enc (held W t), v.toNNReal, a) *
      cis (-decodeAngle (enc (held W t)) v.toNNReal))) = ldr W a t := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (show (0:ℝ) ≤ t from t.2)] at hv
    have hvt : v.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hv.2
    show radialDerivFactor (diskMapRead (enc (held W t), v.toNNReal, a) *
      cis (-decodeAngle (enc (held W t)) v.toNNReal)) = radialDerivFactor (radialImageFactor W v a)
    rw [hread _ hvt, decodeAngle_enc hc, held_eq hvt (mem_Iic.2 le_rfl)]
    rfl
  have he : clkR a t (enc (held W t)) = clk W a t := by
    unfold clkR clk
    rw [hint, hread t le_rfl, pos, Real.toNNReal_coe]
  rw [he]

end Sto

end IGBlueprint.Lib.N35_3
