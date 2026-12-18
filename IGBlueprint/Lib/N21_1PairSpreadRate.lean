import IGBlueprint.Lib.N21_1PairAffineGap
import IGBlueprint.Lib.N21_1PairLogSpread

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

def cutSpreadRate (a : CircleWord) (R : Radial) (i j : a.Idx) (t : ℝ≥0) : ℝ :=
  Real.cot (R.gap a i t/2)-Real.cot (R.gap a j t/2)

theorem rawPrefix_spreadRate_integrable {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T)
    (hR : R.frozen a) {t : ℝ≥0} (ht : t ≤ T) (i j : a.Idx) :
    IntervalIntegrable (fun r : ℝ => cutSpreadRate a R i j r.toNNReal) volume 0 t := by
  have hi (k : a.Idx) := GapContraction.intervalIntegrable_cot
    (X := R.gap a k) (((hR.2.1 _).add continuous_const).sub hR.1)
    ((h t ht).2.2.1 k).1
  exact (hi i).sub (hi j)

theorem rawPrefix_spreadRate_nonneg {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T)
    {t : ℝ≥0} (ht : t ≤ T) {i j : a.Idx} (hij : i ≤ j) :
    ∀ᵐ r ∂volume.restrict (Icc 0 (t:ℝ)), 0≤cutSpreadRate a R i j r.toNNReal := by
  filter_upwards [((h t ht).2.2.1 i).1.1,((h t ht).2.2.1 j).1.1,ae_restrict_mem measurableSet_Icc]
    with r hi hj hr
  have hrt := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
  have ho := (ordered_cut_iff a R r.toNNReal).1 (h _ hrt).1
  exact sub_nonneg.2 (GapPath.antitoneOn_cot_half' hi hj (ho.1 hij))

theorem rawPrefix_spreadRate_primitive {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T)
    (hR : R.frozen a) (hB : B 0=0) (t : ℝ≥0) (ht : t ≤ T) (i j : a.Idx) :
    (∫ r in (0:ℝ)..t, cutSpreadRate a R i j r.toNNReal)=
      (liftedForce a R j 0-liftedForce a R i 0)-
      (liftedForce a R j t-liftedForce a R i t) := by
  -- The primitive identity follows by subtracting the two force
  -- equations. In the local window the two cotangent integrals exist.
  have h0 := h.initial hB
  have hvi := ((h t ht).2.2.1 i).2
  have hvj := ((h t ht).2.2.1 j).2
  have hz (k : a.Idx) : R.V k.val 0=z.2 k := congrArg (fun v : RawState a => v.2 k) h0
  have hi (k : a.Idx) := GapContraction.intervalIntegrable_cot
    (X := R.gap a k) (((hR.2.1 _).add continuous_const).sub hR.1)
    ((h t ht).2.2.1 k).1
  unfold cutSpreadRate
  rw [intervalIntegral.integral_sub (hi i) (hi j)]
  change cotInt (R.gap a i) t-cotInt (R.gap a j) t=_
  unfold liftedForce
  rw [hz i,hz j,hvi,hvj]
  ring

end IGBlueprint.Lib.N21_1Pair
